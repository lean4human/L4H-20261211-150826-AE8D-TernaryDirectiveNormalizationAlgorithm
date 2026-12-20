import Target

-- Part 1: Primitive recursive normalization query on encoded ternary pairs

def ae_applyTbl (tbl : List ℕ) (c : ℕ) : ℕ :=
  tbl.getD c 0

def ae_anti (tbl : List ℕ) (w : List ℕ) : List ℕ :=
  (w.map (ae_applyTbl tbl)).reverse

def ae_isPal (tbl : List ℕ) (w : List ℕ) : Bool :=
  if ae_anti tbl w = w then true else false

def ae_extWord (tbl : List ℕ) (x : List ℕ) (d : ℕ) : List ℕ :=
  x ++ ae_anti tbl (x.take d)

def ae_closure (tbl : List ℕ) (x : List ℕ) : List ℕ :=
  ae_extWord tbl x
    ((List.range (x.length + 1)).findIdx (fun d => ae_isPal tbl (ae_extWord tbl x d)))

def ae_run (L : List (ℕ × List ℕ)) : List ℕ :=
  L.foldl (fun w p => ae_closure p.2 (w ++ [p.1])) []

def ae_tbl0 : List ℕ := [0, 1, 2]
def ae_tbl1 : List ℕ := [0, 2, 1]
def ae_tbl2 : List ℕ := [2, 1, 0]
def ae_tbl3 : List ℕ := [1, 0, 2]

def ae_anyPal (w : List ℕ) : Bool :=
  ae_isPal ae_tbl0 w || ae_isPal ae_tbl1 w || ae_isPal ae_tbl2 w || ae_isPal ae_tbl3 w

def ae_pickTbl (w : List ℕ) : List ℕ :=
  bif ae_isPal ae_tbl0 w then ae_tbl0
  else bif ae_isPal ae_tbl1 w then ae_tbl1
  else bif ae_isPal ae_tbl2 w then ae_tbl2
  else ae_tbl3

def ae_palLengths (w : List ℕ) : List ℕ :=
  (List.range (w.length + 1)).flatMap (fun m => bif ae_anyPal (w.take m) then [m] else [])

def ae_query (arg : ℕ × List (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
  if arg.2.length < arg.1 then none
  else
    let w := ae_run arg.2
    let pals := ae_palLengths w
    let p := pals.getD (arg.1 - 1) 0
    let q := pals.getD arg.1 0
    some (w.getD p 0, ae_pickTbl (w.take q))

-- Part 2: Primrec proofs for ae_query

lemma ae_primrec_applyTbl : Primrec₂ ae_applyTbl :=
  Primrec.list_getD 0

lemma ae_primrec_anti : Primrec₂ ae_anti := by
  unfold ae_anti
  refine Primrec.list_reverse.comp ?_
  exact Primrec.list_map Primrec.snd
    (ae_primrec_applyTbl.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

lemma ae_primrec_isPal : Primrec₂ ae_isPal := by
  unfold ae_isPal
  exact Primrec.ite (Primrec.eq.comp ae_primrec_anti Primrec.snd)
    (Primrec.const true) (Primrec.const false)

lemma ae_primrec_extWord : Primrec (fun p : (List ℕ × List ℕ) × ℕ => ae_extWord p.1.1 p.1.2 p.2) := by
  unfold ae_extWord
  refine Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) ?_
  refine ae_primrec_anti.comp (Primrec.fst.comp Primrec.fst) ?_
  exact Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

lemma ae_primrec_closure : Primrec₂ ae_closure := by
  unfold ae_closure
  refine ae_primrec_extWord.comp (Primrec.pair (Primrec.pair Primrec.fst Primrec.snd) ?_)
  refine Primrec.list_findIdx ?_ ?_
  · exact Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  · exact ae_primrec_isPal.comp (Primrec.fst.comp Primrec.fst)
      (ae_primrec_extWord.comp (Primrec.pair Primrec.fst Primrec.snd))

lemma ae_primrec_run : Primrec ae_run := by
  unfold ae_run
  exact Primrec.list_foldl
    (f := fun L : List (ℕ × List ℕ) => L)
    (g := fun _ => ([] : List ℕ))
    (h := fun _ wp => ae_closure wp.2.2 (wp.1 ++ [wp.2.1]))
    Primrec.id (Primrec.const ([] : List ℕ))
    (ae_primrec_closure.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))

lemma ae_primrec_isPal_const (tbl : List ℕ) : Primrec (ae_isPal tbl) :=
  ae_primrec_isPal.comp (Primrec.const tbl) Primrec.id

lemma ae_primrec_anyPal : Primrec ae_anyPal := by
  unfold ae_anyPal
  refine Primrec.or.comp ?_ (ae_primrec_isPal_const ae_tbl3)
  refine Primrec.or.comp ?_ (ae_primrec_isPal_const ae_tbl2)
  exact Primrec.or.comp (ae_primrec_isPal_const ae_tbl0) (ae_primrec_isPal_const ae_tbl1)

lemma ae_primrec_pickTbl : Primrec ae_pickTbl := by
  unfold ae_pickTbl
  refine Primrec.cond (ae_primrec_isPal_const ae_tbl0) (Primrec.const ae_tbl0) ?_
  refine Primrec.cond (ae_primrec_isPal_const ae_tbl1) (Primrec.const ae_tbl1) ?_
  exact Primrec.cond (ae_primrec_isPal_const ae_tbl2) (Primrec.const ae_tbl2) (Primrec.const ae_tbl3)

lemma ae_primrec_palLengths : Primrec ae_palLengths := by
  unfold ae_palLengths
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) ?_
  refine Primrec.cond (ae_primrec_anyPal.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)) ?_
    (Primrec.const ([] : List ℕ))
  exact Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))

lemma ae_primrec_query : Primrec ae_query := by
  unfold ae_query
  refine Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
    (Primrec.const (none : Option (ℕ × List ℕ))) ?_
  refine Primrec.option_some.comp ?_
  have hw : Primrec (fun arg : ℕ × List (ℕ × List ℕ) => ae_run arg.2) :=
    ae_primrec_run.comp Primrec.snd
  have hpals : Primrec (fun arg : ℕ × List (ℕ × List ℕ) => ae_palLengths (ae_run arg.2)) :=
    ae_primrec_palLengths.comp hw
  have hp : Primrec (fun arg : ℕ × List (ℕ × List ℕ) =>
      (ae_palLengths (ae_run arg.2)).getD (arg.1 - 1) 0) :=
    (Primrec.list_getD 0).comp hpals (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  have hq : Primrec (fun arg : ℕ × List (ℕ × List ℕ) =>
      (ae_palLengths (ae_run arg.2)).getD arg.1 0) :=
    (Primrec.list_getD 0).comp hpals Primrec.fst
  refine Primrec.pair ?_ ?_
  · exact (Primrec.list_getD 0).comp hw hp
  · exact ae_primrec_pickTbl.comp (Primrec.list_take.comp hq hw)

lemma ae_computable_query : Computable ae_query :=
  ae_primrec_query.to_comp

-- Part 3: Involutions on Fin 3 and their encodings

def ae_inv0 : Fin 3 → Fin 3 := fun x => x
def ae_inv1 : Fin 3 → Fin 3 := fun x => match x with | 0 => 0 | 1 => 2 | 2 => 1
def ae_inv2 : Fin 3 → Fin 3 := fun x => match x with | 0 => 2 | 1 => 1 | 2 => 0
def ae_inv3 : Fin 3 → Fin 3 := fun x => match x with | 0 => 1 | 1 => 0 | 2 => 2

lemma ae_inv0_invol : Function.Involutive ae_inv0 := by intro x; fin_cases x <;> decide
lemma ae_inv1_invol : Function.Involutive ae_inv1 := by intro x; fin_cases x <;> decide
lemma ae_inv2_invol : Function.Involutive ae_inv2 := by intro x; fin_cases x <;> decide
lemma ae_inv3_invol : Function.Involutive ae_inv3 := by intro x; fin_cases x <;> decide

def ae_encInv (σ : Fin 3 → Fin 3) : List ℕ :=
  List.ofFn (fun b : Fin 3 => (σ b).val)

lemma ae_encInv_inv0 : ae_encInv ae_inv0 = ae_tbl0 := by decide
lemma ae_encInv_inv1 : ae_encInv ae_inv1 = ae_tbl1 := by decide
lemma ae_encInv_inv2 : ae_encInv ae_inv2 = ae_tbl2 := by decide
lemma ae_encInv_inv3 : ae_encInv ae_inv3 = ae_tbl3 := by decide

lemma ae_invol_fin3_cases (σ : Fin 3 → Fin 3) (hσ : Function.Involutive σ) :
    σ = ae_inv0 ∨ σ = ae_inv1 ∨ σ = ae_inv2 ∨ σ = ae_inv3 := by
  have h0 := hσ 0
  have h1 := hσ 1
  have h2 := hσ 2
  generalize ha : σ 0 = a at h0 h1 h2
  generalize hb : σ 1 = b at h0 h1 h2
  generalize hc : σ 2 = c at h0 h1 h2
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    first
    | (left; funext x; fin_cases x <;> first | exact ha | exact hb | exact hc)
    | (right; left; funext x; fin_cases x <;> first | exact ha | exact hb | exact hc)
    | (right; right; left; funext x; fin_cases x <;> first | exact ha | exact hb | exact hc)
    | (right; right; right; funext x; fin_cases x <;> first | exact ha | exact hb | exact hc)
    | (simp [ha, hb, hc] at h0 h1 h2)

-- Part 4: Antimorphisms, closures, and the core index-reflection lemma

def ae_antimorph (σ : Fin 3 → Fin 3) (w : List (Fin 3)) : List (Fin 3) :=
  (w.map σ).reverse

def ae_isClosure (σ : Fin 3 → Fin 3) (x z : List (Fin 3)) : Prop :=
  x <+: z ∧ ae_antimorph σ z = z ∧
    ∀ y, x <+: y → ae_antimorph σ y = y → z.length ≤ y.length

lemma ae_antimorph_iff_getElem (σ : Fin 3 → Fin 3) (w : List (Fin 3)) :
    ae_antimorph σ w = w ↔
      ∀ (i : ℕ) (hi : i < w.length),
        σ (w[w.length - 1 - i]'(by omega)) = w[i]'hi := by
  unfold ae_antimorph
  rw [List.ext_getElem_iff]
  simp only [List.length_reverse, List.length_map, true_and]
  constructor
  · intro h i hi
    have := h i hi (by simpa using hi)
    simpa [List.getElem_reverse] using this
  · intro h i hi _
    simpa [List.getElem_reverse] using h i hi

lemma ae_pal_getElem {σ : Fin 3 → Fin 3} {w : List (Fin 3)}
    (hw : ae_antimorph σ w = w)
    {i : ℕ} (hi : i < w.length) :
    σ (w[i]'hi) = w[w.length - 1 - i]'(by omega) := by
  have h1 := (ae_antimorph_iff_getElem σ w).mp hw (w.length - 1 - i) (by omega)
  have heq : w.length - 1 - (w.length - 1 - i) = i := by omega
  simpa [heq] using h1

lemma ae_antimorph_append (σ : Fin 3 → Fin 3) (u v : List (Fin 3)) :
    ae_antimorph σ (u ++ v) = ae_antimorph σ v ++ ae_antimorph σ u := by
  simp [ae_antimorph, List.map_append, List.reverse_append]

lemma ae_antimorph_invol {σ : Fin 3 → Fin 3} (hσ : Function.Involutive σ) (w : List (Fin 3)) :
    ae_antimorph σ (ae_antimorph σ w) = w := by
  simp only [ae_antimorph, List.map_reverse, List.map_map, Function.comp_def, List.reverse_reverse]
  induction w with
  | nil => rfl
  | cons a t ih => simp [hσ a, ih]

lemma ae_prefix_getElem {x y : List (Fin 3)} (h : x <+: y) {i : ℕ} (hi : i < x.length) :
    x[i]'hi = y[i]'(Nat.lt_of_lt_of_le hi h.length_le) := by
  rcases h with ⟨t, rfl⟩
  simp [List.getElem_append_left hi]

lemma ae_exists_pal_of_overlap {σ : Fin 3 → Fin 3} (hσ : Function.Involutive σ)
    (x : List (Fin 3)) (M' : ℕ) (h1 : x.length ≤ M') (h2 : M' ≤ 2 * x.length)
    (hov : ∀ (i : ℕ) (hi : i < x.length) (hlo : M' - x.length ≤ i),
      σ (x[i]'hi) = x[M' - 1 - i]'(by omega)) :
    ∃ z : List (Fin 3), x <+: z ∧ ae_antimorph σ z = z ∧ z.length = M' := by
  let z : List (Fin 3) := x ++ ae_antimorph σ (x.take (M' - x.length))
  have hzlen : z.length = M' := by
    simp [z, ae_antimorph, List.length_take]
    omega
  refine ⟨z, List.prefix_append x _, ?_, hzlen⟩
  rw [ae_antimorph_iff_getElem]
  intro i hi
  rw [hzlen] at hi
  have hget : ∀ (t : ℕ) (ht : t < M'),
      z[t]'(hzlen ▸ ht) =
        if hlt : t < x.length then x[t]'hlt
        else σ (x[M' - 1 - t]'(by omega)) := by
    intro t ht
    by_cases hlt : t < x.length
    · simp only [hlt, ↓reduceDIte, z]
      exact List.getElem_append_left hlt
    · simp only [hlt, ↓reduceDIte, z]
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [ae_antimorph, List.getElem_reverse, List.getElem_map, List.length_map,
        List.length_take]
      have hmin : min (M' - x.length) x.length = M' - x.length := Nat.min_eq_left (by omega)
      simp only [hmin, List.getElem_take]
      congr 2
      omega
  have h_lhs := hget (M' - 1 - i) (by omega)
  have h_rhs := hget i hi
  have hj : z.length - 1 - i = M' - 1 - i := by rw [hzlen]
  simp only [hj]
  rw [h_lhs, h_rhs]
  by_cases hi1 : i < x.length
  · by_cases hi2 : M' - 1 - i < x.length
    · simp only [hi1, hi2, ↓reduceDIte]
      have := hov (M' - 1 - i) hi2 (by omega)
      have heq : M' - 1 - (M' - 1 - i) = i := by omega
      simpa [heq] using this
    · simp only [hi1, hi2, ↓reduceDIte]
      have heq : M' - 1 - (M' - 1 - i) = i := by omega
      simp only [heq, hσ (x[i]'hi1)]
  · have hi2 : M' - 1 - i < x.length := by omega
    simp only [hi1, hi2, ↓reduceDIte]

-- Core index-reflection lemma
lemma ae_closure_of_prefix_of_closure
    {σ τ : Fin 3 → Fin 3} (hσ : Function.Involutive σ)
    {x W' : List (Fin 3)} (hcl : ae_isClosure σ x W')
    {p q : ℕ} (hp : x.length ≤ p + 1) (hpq : p + 1 ≤ q) (hq : q ≤ W'.length)
    (hQ : ae_antimorph τ (W'.take q) = W'.take q) :
    ae_isClosure τ (W'.take (p + 1)) (W'.take q) := by
  refine ⟨?_, hQ, ?_⟩
  · refine ⟨(W'.take q).drop (p + 1), ?_⟩
    have htake : (W'.take q).take (p + 1) = W'.take (p + 1) := by
      rw [List.take_take, Nat.min_eq_left hpq]
    rw [← htake, List.take_append_drop]
  · intro y hxy hy
    by_contra hlt
    push Not at hlt
    have hqlen : (W'.take q).length = q := List.length_take_of_le hq
    rw [hqlen] at hlt
    set ℓ := y.length
    have hℓ_ge : p + 1 ≤ ℓ := by
      have := hxy.length_le
      rw [List.length_take_of_le (le_trans hpq hq)] at this
      exact this
    have hWlen : W'.length ≤ 2 * x.length := by
      have h2 := hcl.2.2 (x ++ ae_antimorph σ x) (List.prefix_append x _) ?_
      · simp only [List.length_append, ae_antimorph, List.length_reverse, List.length_map] at h2
        omega
      · rw [ae_antimorph_append, ae_antimorph_invol hσ]
    set M := W'.length
    set M' := M - (q - ℓ)
    have hM'_ge : x.length ≤ M' := by omega
    have hM'_lt : M' < M := by omega
    have hM'_le : M' ≤ 2 * x.length := by omega
    have hov : ∀ (i : ℕ) (hi : i < x.length) (hlo : M' - x.length ≤ i),
        σ (x[i]'hi) = x[M' - 1 - i]'(by omega) := by
      intro i hi hlo
      have hiW : i < W'.length := lt_of_lt_of_le hi hcl.1.length_le
      have hxi : x[i]'hi = W'[i]'hiW := ae_prefix_getElem hcl.1 hi
      rw [hxi, ae_pal_getElem hcl.2.1 hiW]
      set j := M - 1 - i
      have hjq : j < q := by omega
      have hjq' : j < (W'.take q).length := by rw [hqlen]; exact hjq
      have hjW : j < W'.length := lt_of_lt_of_le hjq hq
      have hWj : W'[j]'hjW = (W'.take q)[j]'hjq' := by
        simp [List.getElem_take]
      rw [hWj]
      have hpalQ := (ae_antimorph_iff_getElem τ (W'.take q)).mp hQ j hjq'
      rw [← hpalQ]
      set k := (W'.take q).length - 1 - j
      have hk_eq : k = q - 1 - j := by simp [k, hqlen]
      have hk_le_p : k < p + 1 := by omega
      have hplen : (W'.take (p + 1)).length = p + 1 := List.length_take_of_le (le_trans hpq hq)
      have hQk : (W'.take q)[k]'(by omega) = (W'.take (p + 1))[k]'(by rw [hplen]; exact hk_le_p) := by
        simp [List.getElem_take]
      rw [hQk]
      have hxk : (W'.take (p + 1))[k]'(by rw [hplen]; exact hk_le_p) = y[k]'(by omega) :=
        ae_prefix_getElem hxy (by rw [hplen]; exact hk_le_p)
      rw [hxk, ae_pal_getElem hy (by omega)]
      have hidx_eq : ℓ - 1 - k = M' - 1 - i := by omega
      have hidx_lt : M' - 1 - i < x.length := by omega
      have hy_eq : y[ℓ - 1 - k]'(by omega) =
          (W'.take (p + 1))[M' - 1 - i]'(by rw [hplen]; omega) := by
        have h1 := ae_prefix_getElem hxy (i := M' - 1 - i) (by rw [hplen]; omega)
        simp only [hidx_eq]
        exact h1.symm
      rw [hy_eq]
      simp only [List.getElem_take]
      exact (ae_prefix_getElem hcl.1 hidx_lt).symm
    rcases ae_exists_pal_of_overlap hσ x M' hM'_ge hM'_le hov with ⟨z, hxz, hzpal, hzlen⟩
    have hle := hcl.2.2 z hxz hzpal
    omega

-- Part 5: Connecting List ℕ computable operations with List (Fin 3)

lemma ae_applyTbl_encInv (σ : Fin 3 → Fin 3) (a : Fin 3) :
    ae_applyTbl (ae_encInv σ) a.val = (σ a).val := by
  fin_cases a <;> rfl

lemma ae_anti_encInv (σ : Fin 3 → Fin 3) (w : List (Fin 3)) :
    ae_anti (ae_encInv σ) (w.map Fin.val) = (ae_antimorph σ w).map Fin.val := by
  simp only [ae_anti, ae_antimorph, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact ae_applyTbl_encInv σ a

lemma ae_isPal_encInv (σ : Fin 3 → Fin 3) (w : List (Fin 3)) :
    ae_isPal (ae_encInv σ) (w.map Fin.val) = true ↔ ae_antimorph σ w = w := by
  simp only [ae_isPal, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, ae_anti_encInv]
  exact (List.map_injective_iff.mpr Fin.val_injective).eq_iff

lemma ae_isClosure_unique {σ : Fin 3 → Fin 3} (hσ : Function.Involutive σ)
    {x z₁ z₂ : List (Fin 3)} (h₁ : ae_isClosure σ x z₁) (h₂ : ae_isClosure σ x z₂) :
    z₁ = z₂ := by
  have hlen : z₁.length = z₂.length :=
    le_antisymm (h₁.2.2 z₂ h₂.1 h₂.2.1) (h₂.2.2 z₁ h₁.1 h₁.2.1)
  have h2x : z₁.length ≤ 2 * x.length := by
    have h := h₁.2.2 (x ++ ae_antimorph σ x) (List.prefix_append x _)
      (by rw [ae_antimorph_append, ae_antimorph_invol hσ])
    simp only [List.length_append, ae_antimorph, List.length_reverse, List.length_map] at h
    omega
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  by_cases hix : i < x.length
  · rw [← ae_prefix_getElem h₁.1 hix, ← ae_prefix_getElem h₂.1 hix]
  · have hj : z₁.length - 1 - i < x.length := by omega
    have hj2 : z₂.length - 1 - i < x.length := by omega
    have h1 := (ae_antimorph_iff_getElem σ z₁).mp h₁.2.1 i hi₁
    have h2 := (ae_antimorph_iff_getElem σ z₂).mp h₂.2.1 i hi₂
    rw [← h1, ← h2]
    congr 1
    have eq1 := ae_prefix_getElem h₁.1 hj
    have eq2 := ae_prefix_getElem h₂.1 hj2
    rw [← eq1, ← eq2]
    congr 1
    omega

lemma ae_extWord_encInv (σ : Fin 3 → Fin 3) (x : List (Fin 3)) (d : ℕ) :
    ae_extWord (ae_encInv σ) (x.map Fin.val) d =
      (x ++ ae_antimorph σ (x.take d)).map Fin.val := by
  unfold ae_extWord
  rw [List.map_append, ← List.map_take, ae_anti_encInv]

lemma ae_closure_encInv {σ : Fin 3 → Fin 3} (hσ : Function.Involutive σ)
    {x z : List (Fin 3)} (hz : ae_isClosure σ x z) :
    ae_closure (ae_encInv σ) (x.map Fin.val) = z.map Fin.val := by
  unfold ae_closure
  set f : ℕ → Bool := fun d => ae_isPal (ae_encInv σ) (ae_extWord (ae_encInv σ) (x.map Fin.val) d)
  set idx := (List.range ((x.map Fin.val).length + 1)).findIdx f
  have hf_x : f x.length = true := by
    simp only [f, ae_extWord_encInv, ae_isPal_encInv, List.take_length]
    rw [ae_antimorph_append, ae_antimorph_invol hσ]
  have hmem : x.length ∈ List.range ((x.map Fin.val).length + 1) := by
    simp
  have hlt : idx < (List.range ((x.map Fin.val).length + 1)).length := by
    rw [List.findIdx_lt_length]
    exact ⟨x.length, hmem, hf_x⟩
  have hidx_le : idx ≤ x.length := by
    simp only [List.length_range, List.length_map] at hlt
    omega
  have hidx_val : (List.range ((x.map Fin.val).length + 1))[idx]'hlt = idx :=
    List.getElem_range hlt
  have hf_idx : f idx = true := by
    have := List.findIdx_getElem (w := hlt)
    rwa [hidx_val] at this
  have hmin : ∀ j < idx, f j = false := by
    intro j hj
    have hjlt : j < (List.range ((x.map Fin.val).length + 1)).length := lt_trans hj hlt
    have := List.not_of_lt_findIdx hj
    rw [List.getElem_range hjlt] at this
    simpa using this
  let z0 : List (Fin 3) := x ++ ae_antimorph σ (x.take idx)
  have hz0_pal : ae_antimorph σ z0 = z0 := by
    have h1 : ae_isPal (ae_encInv σ) (z0.map Fin.val) = true := by
      simpa [f, z0, ae_extWord_encInv] using hf_idx
    exact (ae_isPal_encInv σ z0).mp h1
  have hz0_len : z0.length = x.length + idx := by
    simp [z0, ae_antimorph, List.length_take, Nat.min_eq_left hidx_le]
  have hz0_cl : ae_isClosure σ x z0 := by
    refine ⟨List.prefix_append x _, hz0_pal, ?_⟩
    intro y hxy hy
    by_contra hlt_y
    push Not at hlt_y
    have hylen_ge : x.length ≤ y.length := hxy.length_le
    set d := y.length - x.length
    have hd_lt : d < idx := by omega
    have hd_le : d ≤ x.length := le_trans (le_of_lt hd_lt) hidx_le
    have hy_eq : y = x ++ ae_antimorph σ (x.take d) := by
      apply List.ext_getElem (by simp [ae_antimorph, List.length_take, Nat.min_eq_left hd_le]; omega)
      intro i hi1 hi2
      by_cases hix : i < x.length
      · rw [List.getElem_append_left hix]
        exact (ae_prefix_getElem hxy hix).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hix)]
        have h1 := (ae_antimorph_iff_getElem σ y).mp hy i hi1
        rw [← h1]
        have hj : y.length - 1 - i < d := by omega
        have hjx : y.length - 1 - i < x.length := lt_of_lt_of_le hj hd_le
        rw [← ae_prefix_getElem hxy hjx]
        simp only [ae_antimorph, List.getElem_reverse, List.getElem_map, List.length_map,
          List.length_take, Nat.min_eq_left hd_le, List.getElem_take]
        congr 2
        omega
    have hf_d : f d = true := by
      simp only [f, ae_extWord_encInv, ae_isPal_encInv]
      rwa [← hy_eq]
    have := hmin d hd_lt
    rw [hf_d] at this
    exact Bool.noConfusion this
  have hzeq : z0 = z := ae_isClosure_unique hσ hz0_cl hz
  rw [← hzeq, ae_extWord_encInv]

lemma ae_run_prefix
    (δ : ℕ → Fin 3) (σ : ℕ → Fin 3 → Fin 3) (W : ℕ → List (Fin 3))
    (hσ : ∀ n, Function.Involutive (σ n))
    (hW0 : W 0 = [])
    (hWstep : ∀ n, ae_isClosure (σ (n + 1)) (W n ++ [δ (n + 1)]) (W (n + 1)))
    (k : ℕ) :
    ae_run (List.ofFn (fun i : Fin k => ((δ (i.val + 1)).val, ae_encInv (σ (i.val + 1))))) =
      (W k).map Fin.val := by
  induction k with
  | zero =>
    simp [ae_run, hW0]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    unfold ae_run
    rw [List.foldl_append]
    change ae_closure (ae_encInv (σ (k + 1)))
      (ae_run (List.ofFn (fun i : Fin k => ((δ (i.val + 1)).val, ae_encInv (σ (i.val + 1))))) ++
        [(δ (k + 1)).val]) = (W (k + 1)).map Fin.val
    rw [ih]
    have hmap : (W k).map Fin.val ++ [(δ (k + 1)).val] = (W k ++ [δ (k + 1)]).map Fin.val := by
      simp
    rw [hmap]
    exact ae_closure_encInv (hσ (k + 1)) (hWstep k)

-- Part 6: Palindromic prefix enumeration and final theorem

def ae_wordPrefix (u : ℕ → Fin 3) (m : ℕ) : List (Fin 3) :=
  List.ofFn (fun i : Fin m => u i.val)

lemma ae_anyPal_iff (w : List (Fin 3)) :
    ae_anyPal (w.map Fin.val) = true ↔
      ∃ σ : Fin 3 → Fin 3, Function.Involutive σ ∧ ae_antimorph σ w = w := by
  unfold ae_anyPal
  simp only [Bool.or_eq_true, ← ae_encInv_inv0, ← ae_encInv_inv1, ← ae_encInv_inv2,
    ← ae_encInv_inv3, ae_isPal_encInv]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨ae_inv0, ae_inv0_invol, h⟩
    · exact ⟨ae_inv1, ae_inv1_invol, h⟩
    · exact ⟨ae_inv2, ae_inv2_invol, h⟩
    · exact ⟨ae_inv3, ae_inv3_invol, h⟩
  · rintro ⟨σ, hσ, h⟩
    rcases ae_invol_fin3_cases σ hσ with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

def ae_pickInv (w : List (Fin 3)) : Fin 3 → Fin 3 :=
  bif ae_isPal ae_tbl0 (w.map Fin.val) then ae_inv0
  else bif ae_isPal ae_tbl1 (w.map Fin.val) then ae_inv1
  else bif ae_isPal ae_tbl2 (w.map Fin.val) then ae_inv2
  else ae_inv3

lemma ae_pickInv_invol (w : List (Fin 3)) : Function.Involutive (ae_pickInv w) := by
  unfold ae_pickInv
  cases ae_isPal ae_tbl0 (w.map Fin.val)
  · cases ae_isPal ae_tbl1 (w.map Fin.val)
    · cases ae_isPal ae_tbl2 (w.map Fin.val)
      · exact ae_inv3_invol
      · exact ae_inv2_invol
    · exact ae_inv1_invol
  · exact ae_inv0_invol

lemma ae_encInv_pickInv (w : List (Fin 3)) :
    ae_encInv (ae_pickInv w) = ae_pickTbl (w.map Fin.val) := by
  unfold ae_pickInv ae_pickTbl
  cases ae_isPal ae_tbl0 (w.map Fin.val)
  · cases ae_isPal ae_tbl1 (w.map Fin.val)
    · cases ae_isPal ae_tbl2 (w.map Fin.val)
      · exact ae_encInv_inv3
      · exact ae_encInv_inv2
    · exact ae_encInv_inv1
  · exact ae_encInv_inv0

lemma ae_pickInv_fixes (w : List (Fin 3))
    (h : ∃ σ : Fin 3 → Fin 3, Function.Involutive σ ∧ ae_antimorph σ w = w) :
    ae_antimorph (ae_pickInv w) w = w := by
  have hany : ae_anyPal (w.map Fin.val) = true := (ae_anyPal_iff w).mpr h
  unfold ae_anyPal at hany
  unfold ae_pickInv
  cases h0 : ae_isPal ae_tbl0 (w.map Fin.val)
  · cases h1 : ae_isPal ae_tbl1 (w.map Fin.val)
    · cases h2 : ae_isPal ae_tbl2 (w.map Fin.val)
      · simp only [h0, h1, h2, Bool.false_or] at hany
        rw [← ae_encInv_inv3] at hany
        exact (ae_isPal_encInv ae_inv3 w).mp hany
      · rw [← ae_encInv_inv2] at h2
        exact (ae_isPal_encInv ae_inv2 w).mp h2
    · rw [← ae_encInv_inv1] at h1
      exact (ae_isPal_encInv ae_inv1 w).mp h1
  · rw [← ae_encInv_inv0] at h0
    exact (ae_isPal_encInv ae_inv0 w).mp h0

lemma ae_palLengths_eq_filter (w : List ℕ) :
    ae_palLengths w = (List.range (w.length + 1)).filter (fun m => ae_anyPal (w.take m)) := by
  unfold ae_palLengths
  induction (List.range (w.length + 1)) with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases ae_anyPal (w.take a) <;>
      simp only [Bool.cond_true, Bool.cond_false, List.nil_append, List.cons_append,
        Bool.false_eq_true, ite_true, ite_false, ih]

lemma ae_palLengths_prefix (u : ℕ → Fin 3) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    ae_palLengths ((ae_wordPrefix u M₁).map Fin.val) <+:
      ae_palLengths ((ae_wordPrefix u M₂).map Fin.val) := by
  rw [ae_palLengths_eq_filter, ae_palLengths_eq_filter]
  simp only [List.length_map, ae_wordPrefix, List.length_ofFn]
  have hrange : List.range (M₂ + 1) =
      List.range (M₁ + 1) ++ (List.range (M₂ - M₁)).map (M₁ + 1 + ·) := by
    have : M₂ + 1 = (M₁ + 1) + (M₂ - M₁) := by omega
    rw [this, List.range_add]
  rw [hrange, List.filter_append]
  have hagree :
      (List.range (M₁ + 1)).filter
        (fun m => ae_anyPal (((List.ofFn fun i : Fin M₁ => u i.val).map Fin.val).take m)) =
      (List.range (M₁ + 1)).filter
        (fun m => ae_anyPal (((List.ofFn fun i : Fin M₂ => u i.val).map Fin.val).take m)) := by
    apply List.filter_congr
    intro m hm
    rw [List.mem_range] at hm
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp [List.getElem_take]
  rw [hagree]
  exact List.prefix_append _ _

lemma ae_palLengths_strictMono (w : List ℕ) :
    (ae_palLengths w).Pairwise (· < ·) := by
  rw [ae_palLengths_eq_filter]
  exact List.Pairwise.filter _ List.pairwise_lt_range

lemma ae_mem_palLengths {w : List ℕ} {m : ℕ} :
    m ∈ ae_palLengths w ↔ m ≤ w.length ∧ ae_anyPal (w.take m) = true := by
  rw [ae_palLengths_eq_filter, List.mem_filter, List.mem_range, Nat.lt_succ_iff]

lemma ae_wordPrefix_take (u : ℕ → Fin 3) {m M : ℕ} (hm : m ≤ M) :
    (ae_wordPrefix u M).take m = ae_wordPrefix u m := by
  apply List.ext_getElem
  · simp [ae_wordPrefix, Nat.min_eq_left hm]
  · intro i hi1 hi2
    simp [ae_wordPrefix, List.getElem_take]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨ae_query, ae_computable_query, ?_⟩
  intro δ σ u W hσ hgen
  rcases hgen with ⟨hW0, hWstep, hWpref⟩
  change ∀ n, ae_isClosure (σ (n + 1)) (W n ++ [δ (n + 1)]) (W (n + 1)) at hWstep
  change ∀ n, W n = ae_wordPrefix u (W n).length at hWpref
  have hW_strict : ∀ k, (W k).length < (W (k + 1)).length := by
    intro k
    have hle := (hWstep k).1.length_le
    simp only [List.length_append, List.length_singleton] at hle
    omega
  have hW_mono : StrictMono (fun k => (W k).length) :=
    strictMono_nat_of_lt_succ hW_strict
  have hW_anyPal : ∀ k, ae_anyPal ((ae_wordPrefix u (W k).length).map Fin.val) = true := by
    intro k
    rw [← hWpref k, ae_anyPal_iff]
    cases k with
    | zero =>
      exact ⟨ae_inv0, ae_inv0_invol, by simp [hW0, ae_antimorph]⟩
    | succ k =>
      exact ⟨σ (k + 1), hσ (k + 1), (hWstep k).2.1⟩
  have hpals_len : ∀ k, k + 1 ≤ (ae_palLengths ((W k).map Fin.val)).length := by
    intro k
    have hsub : (List.range (k + 1)).map (fun j => (W j).length) ⊆
        ae_palLengths ((W k).map Fin.val) := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      rw [ae_mem_palLengths]
      have hjk : j ≤ k := by omega
      have hlen : (W j).length ≤ (W k).length := hW_mono.monotone hjk
      refine ⟨by simpa using hlen, ?_⟩
      rw [hWpref k, ← List.map_take, ae_wordPrefix_take u hlen]
      exact hW_anyPal j
    have hnd : ((List.range (k + 1)).map (fun j => (W j).length)).Nodup :=
      List.Nodup.map hW_mono.injective List.nodup_range
    have hfs : ((List.range (k + 1)).map (fun j => (W j).length)).toFinset ⊆
        (ae_palLengths ((W k).map Fin.val)).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub hx
    have hc1 := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range] at hc1
    exact le_trans hc1 (List.toFinset_card_le _)
  let palLen : ℕ → ℕ := fun n => (ae_palLengths ((W n).map Fin.val)).getD n 0
  have hpalLen_eq : ∀ n k, n ≤ k →
      palLen n = (ae_palLengths ((W k).map Fin.val)).getD n 0 := by
    intro n k hnk
    have hpref : ae_palLengths ((W n).map Fin.val) <+: ae_palLengths ((W k).map Fin.val) := by
      rw [hWpref n, hWpref k]
      exact ae_palLengths_prefix u (hW_mono.monotone hnk)
    have hlt : n < (ae_palLengths ((W n).map Fin.val)).length := by
      have := hpals_len n; omega
    have hlt2 : n < (ae_palLengths ((W k).map Fin.val)).length :=
      lt_of_lt_of_le hlt hpref.length_le
    simp only [palLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hlt2, Option.getD_some]
    rcases hpref with ⟨t, ht⟩
    simp only [← ht, List.getElem_append_left hlt]
  have hpalLen_zero : palLen 0 = 0 := by
    have hlt : 0 < (ae_palLengths ((W 0).map Fin.val)).length := by
      have := hpals_len 0; omega
    have hmem : palLen 0 ∈ ae_palLengths ((W 0).map Fin.val) := by
      simp only [palLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have hle0 := (ae_mem_palLengths.mp hmem).1
    simp [hW0] at hle0
    exact hle0
  have hpalLen_strict : ∀ n, palLen n < palLen (n + 1) := by
    intro n
    rw [hpalLen_eq n (n + 1) (Nat.le_succ n)]
    have hlt1 : n < (ae_palLengths ((W (n + 1)).map Fin.val)).length := by
      have := hpals_len (n + 1); omega
    have hlt2 : n + 1 < (ae_palLengths ((W (n + 1)).map Fin.val)).length := by
      have := hpals_len (n + 1); omega
    simp only [palLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem hlt2, Option.getD_some]
    exact List.pairwise_iff_getElem.mp (ae_palLengths_strictMono _) n (n + 1) hlt1 hlt2 (Nat.lt_succ_self n)
  have hpalLen_le_W : ∀ n, palLen n ≤ (W n).length := by
    intro n
    have hlt : n < (ae_palLengths ((W n).map Fin.val)).length := by
      have := hpals_len n; omega
    have hmem : palLen n ∈ ae_palLengths ((W n).map Fin.val) := by
      simp only [palLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have := (ae_mem_palLengths.mp hmem).1
    simpa using this
  have hpalLen_isPal : ∀ n, ∃ τ : Fin 3 → Fin 3,
      Function.Involutive τ ∧
        ae_antimorph τ (ae_wordPrefix u (palLen n)) = ae_wordPrefix u (palLen n) := by
    intro n
    have hlt : n < (ae_palLengths ((W n).map Fin.val)).length := by
      have := hpals_len n; omega
    have hmem : palLen n ∈ ae_palLengths ((W n).map Fin.val) := by
      simp only [palLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have h2 := (ae_mem_palLengths.mp hmem).2
    rw [hWpref n, ← List.map_take, ae_wordPrefix_take u (hpalLen_le_W n), ae_anyPal_iff] at h2
    exact h2
  let outputStage : ℕ → List (Fin 3) := fun n => ae_wordPrefix u (palLen n)
  let outputLetter : ℕ → Fin 3 := fun n => match n with | 0 => 0 | n + 1 => u (palLen n)
  let outputInvolution : ℕ → Fin 3 → Fin 3 := fun n =>
    match n with | 0 => ae_inv0 | n + 1 => ae_pickInv (outputStage (n + 1))
  refine ⟨outputLetter, outputInvolution, outputStage, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact ae_inv0_invol
    | succ n => exact ae_pickInv_invol _
  · refine ⟨?_, ?_, ?_⟩
    · simp [outputStage, hpalLen_zero, ae_wordPrefix]
    · intro n
      have hexk : ∃ k, (W k).length ≤ palLen n ∧ palLen n < (W (k + 1)).length := by
        have hlt_n : palLen n < (W (palLen n + 1)).length := by
          have h1 : palLen n + 1 ≤ (W (palLen n + 1)).length := hW_mono.id_le (palLen n + 1)
          omega
        suffices ∀ m, palLen n < (W m).length →
            ∃ k, (W k).length ≤ palLen n ∧ palLen n < (W (k + 1)).length from
          this (palLen n + 1) hlt_n
        intro m
        induction m with
        | zero => simp [hW0]
        | succ m ih =>
          intro hm
          by_cases hle : (W m).length ≤ palLen n
          · exact ⟨m, hle, hm⟩
          · exact ih (Nat.lt_of_not_ge hle)
      rcases hexk with ⟨k, hk_le, hk_lt⟩
      have hq_le : palLen (n + 1) ≤ (W (k + 1)).length := by
        set M := max (n + 1) (k + 1)
        have hmem_W : (W (k + 1)).length ∈ ae_palLengths ((W M).map Fin.val) := by
          rw [ae_mem_palLengths]
          have hlen : (W (k + 1)).length ≤ (W M).length := hW_mono.monotone (le_max_right _ _)
          refine ⟨by simpa using hlen, ?_⟩
          rw [hWpref M, ← List.map_take, ae_wordPrefix_take u hlen]
          exact hW_anyPal (k + 1)
        rw [List.mem_iff_getElem] at hmem_W
        rcases hmem_W with ⟨idx, hidx, hget⟩
        have hlt_n : n < (ae_palLengths ((W M).map Fin.val)).length := by
          have := hpals_len M; omega
        have hlt_n1 : n + 1 < (ae_palLengths ((W M).map Fin.val)).length := by
          have := hpals_len M; omega
        have hget_n : (ae_palLengths ((W M).map Fin.val))[n]'hlt_n = palLen n := by
          rw [hpalLen_eq n M (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_n]
        have hget_n1 : (ae_palLengths ((W M).map Fin.val))[n + 1]'hlt_n1 = palLen (n + 1) := by
          rw [hpalLen_eq (n + 1) M (le_max_left _ _)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_n1]
        have hpw := List.pairwise_iff_getElem.mp (ae_palLengths_strictMono ((W M).map Fin.val))
        have hn_lt_idx : n < idx := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt_idx
          · rw [hget_n] at hget; omega
          · have := hpw idx n hidx hlt_n hlt_idx
            rw [hget, hget_n] at this; omega
        have hn1_le_idx : n + 1 ≤ idx := hn_lt_idx
        rcases eq_or_lt_of_le hn1_le_idx with rfl | hlt_n1_idx
        · rw [hget_n1] at hget; omega
        · have := hpw (n + 1) idx hlt_n1 hidx hlt_n1_idx
          rw [hget, hget_n1] at this; omega
      have hp_ge : (W k ++ [δ (k + 1)]).length ≤ palLen n + 1 := by
        simp; omega
      have hpq : palLen n + 1 ≤ palLen (n + 1) := hpalLen_strict n
      have hQ_eq : (W (k + 1)).take (palLen (n + 1)) = outputStage (n + 1) := by
        rw [hWpref (k + 1), ae_wordPrefix_take u hq_le]
      have hQ_pal : ae_antimorph (outputInvolution (n + 1)) ((W (k + 1)).take (palLen (n + 1))) =
          (W (k + 1)).take (palLen (n + 1)) := by
        rw [hQ_eq]
        exact ae_pickInv_fixes (outputStage (n + 1)) (hpalLen_isPal (n + 1))
      have hcl := ae_closure_of_prefix_of_closure (hσ (k + 1))
        (hWstep k) hp_ge hpq hq_le hQ_pal
      have hP_eq : (W (k + 1)).take (palLen n + 1) = outputStage n ++ [outputLetter (n + 1)] := by
        rw [hWpref (k + 1), ae_wordPrefix_take u (le_trans hpq hq_le)]
        simp only [outputStage, outputLetter, ae_wordPrefix, List.ofFn_succ', List.concat_eq_append,
          Fin.val_castSucc, Fin.val_last]
      rw [hP_eq, hQ_eq] at hcl
      exact hcl
    · intro n
      simp [outputStage, ae_wordPrefix]
  · intro m hm
    have hlt_M : m ≤ (W m).length := hW_mono.id_le m
    have hmem : m ∈ ae_palLengths ((W m).map Fin.val) := by
      rw [ae_mem_palLengths]
      refine ⟨by simpa using hlt_M, ?_⟩
      rw [hWpref m, ← List.map_take, ae_wordPrefix_take u hlt_M, ae_anyPal_iff]
      exact hm
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨n, hn, hget⟩
    refine ⟨n, ?_⟩
    set M := max m n
    have hpref : ae_palLengths ((W m).map Fin.val) <+: ae_palLengths ((W M).map Fin.val) := by
      rw [hWpref m, hWpref M]
      exact ae_palLengths_prefix u (hW_mono.monotone (le_max_left m n))
    have hnM : n < (ae_palLengths ((W M).map Fin.val)).length :=
      lt_of_lt_of_le hn hpref.length_le
    have hpal_n : palLen n = m := by
      rw [hpalLen_eq n M (le_max_right m n)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnM, Option.getD_some]
      rcases hpref with ⟨t, ht⟩
      simp only [← ht, List.getElem_append_left hn]
      exact hget
    change ae_wordPrefix u (palLen n) = ae_wordPrefix u m
    rw [hpal_n]
  · intro n
    refine ⟨n + 1, ?_, ?_⟩
    · simp only [ae_query, List.length_ofFn, lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel]
      have hrun := ae_run_prefix δ σ W hσ hW0 hWstep (n + 1)
      change ae_run (List.ofFn fun i : Fin (n + 1) =>
        ((δ (i.val + 1)).val, List.ofFn fun b : Fin 3 => (σ (i.val + 1) b).val)) =
        (W (n + 1)).map Fin.val at hrun
      rw [hrun]
      congr 1
      have hp : (ae_palLengths ((W (n + 1)).map Fin.val)).getD n 0 = palLen n :=
        (hpalLen_eq n (n + 1) (Nat.le_succ n)).symm
      have hq : (ae_palLengths ((W (n + 1)).map Fin.val)).getD (n + 1) 0 = palLen (n + 1) := rfl
      rw [hp, hq]
      have hlt_p : palLen n < (W (n + 1)).length :=
        lt_of_lt_of_le (hpalLen_strict n) (hpalLen_le_W (n + 1))
      have htake_q : ((W (n + 1)).map Fin.val).take (palLen (n + 1)) =
          (outputStage (n + 1)).map Fin.val := by
        rw [hWpref (n + 1), ← List.map_take, ae_wordPrefix_take u (hpalLen_le_W (n + 1))]
      rw [htake_q, ← ae_encInv_pickInv]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_p)]
      simp only [Option.getD_some, List.getElem_map]
      have hgetW : (W (n + 1))[palLen n]'hlt_p = u (palLen n) := by
        have h1 : (W (n + 1))[palLen n]? = (ae_wordPrefix u (W (n + 1)).length)[palLen n]? :=
          congrArg (·[palLen n]?) (hWpref (n + 1))
        rw [List.getElem?_eq_getElem hlt_p,
          List.getElem?_eq_getElem (by simpa [ae_wordPrefix] using hlt_p)] at h1
        simpa [ae_wordPrefix] using Option.some.inj h1
      rw [hgetW]
    · intro j hj
      simp [ae_query, hj]

import Mathlib

def wishpool_target_prop : Prop :=
  let LetterImageCode := ℕ × List ℕ
  let encode : Fin 3 → (Fin 3 → Fin 3) → LetterImageCode :=
    fun a σ => (a.val, List.ofFn (fun b : Fin 3 => (σ b).val))
  let antimorphism : (Fin 3 → Fin 3) → List (Fin 3) → List (Fin 3) :=
    fun σ w => (w.map σ).reverse
  let wordPrefix : (ℕ → Fin 3) → ℕ → List (Fin 3) :=
    fun u m => List.ofFn (fun i : Fin m => u i.val)
  let isClosure : (Fin 3 → Fin 3) → List (Fin 3) → List (Fin 3) → Prop :=
    fun σ x z =>
      x <+: z ∧ antimorphism σ z = z ∧
        ∀ y, x <+: y → antimorphism σ y = y → z.length ≤ y.length
  let generates :
      (ℕ → Fin 3) → (ℕ → Fin 3 → Fin 3) →
        (ℕ → Fin 3) → (ℕ → List (Fin 3)) → Prop :=
    fun δ σ u W =>
      W 0 = [] ∧
        (∀ n, isClosure (σ (n + 1)) (W n ++ [δ (n + 1)]) (W (n + 1))) ∧
        ∀ n, W n = wordPrefix u (W n).length
  let isNormalized : (ℕ → Fin 3) → (ℕ → List (Fin 3)) → Prop :=
    fun u W =>
      ∀ m,
        (∃ σ : Fin 3 → Fin 3,
          Function.Involutive σ ∧ antimorphism σ (wordPrefix u m) = wordPrefix u m) →
          ∃ n, W n = wordPrefix u m
  ∃ query : ℕ × List LetterImageCode → Option LetterImageCode,
    Computable query ∧
    ∀ (δ : ℕ → Fin 3) (σ : ℕ → Fin 3 → Fin 3)
      (u : ℕ → Fin 3) (W : ℕ → List (Fin 3)),
      (∀ n, Function.Involutive (σ n)) →
      generates δ σ u W →
      ∃ (outputLetter : ℕ → Fin 3) (outputInvolution : ℕ → Fin 3 → Fin 3)
        (outputStage : ℕ → List (Fin 3)),
        (∀ n, Function.Involutive (outputInvolution n)) ∧
        generates outputLetter outputInvolution u outputStage ∧
        isNormalized u outputStage ∧
        ∀ n,
          let read (k : ℕ) :=
            query (n + 1, List.ofFn (fun i : Fin k =>
              encode (δ (i.val + 1)) (σ (i.val + 1))))
          ∃ k, read k = some (encode (outputLetter (n + 1)) (outputInvolution (n + 1))) ∧
            ∀ j < k, read j = none

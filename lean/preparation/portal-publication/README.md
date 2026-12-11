# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An effective normalization algorithm for ternary directive bi-sequences

## Original statement

    Let $A=\{0,1,2\}$. Let $R$ reverse a word and let $E_i$ reverse a word and exchange the two letters other than $i$. The four involutory antimorphisms of $A^*$ are $R,E_0,E_1,E_2$.
    
    A directive bi-sequence $(\Delta,\Theta)=((\delta_i)_{i\ge 1},(\vartheta_i)_{i\ge 1})$ has letters $\delta_i\in A$ and involutory antimorphisms $\vartheta_i$ of $A^*$. It generates the infinite word $u(\Delta,\Theta)$ with nested stages
    $$
    w_0=\varepsilon,\qquad w_{n+1}=(w_n\delta_{n+1})^{\vartheta_{n+1}}\qquad(n\ge 0).
    $$
    The directive bi-sequence is normalized if these stages contain every finite prefix of $u(\Delta,\Theta)$ fixed by any of the four involutory antimorphisms.
    
    Construct an effective procedure that transforms every ternary directive bi-sequence into a normalized directive bi-sequence $(\widetilde\Delta,\widetilde\Theta)$ such that
    $$
    u(\widetilde\Delta,\widetilde\Theta)=u(\Delta,\Theta).
    $$
    Each output pair must be determined after reading a finite prefix of the input. The requirement applies also to directives whose generated word uses fewer than three letters, including constant words.

## Source or original work

    Josef Florian and Ľubomíra Dvořáková, “On periodicity of generalized pseudostandard words,” first arXiv version, 9 August 2015, identifier 1508.02020v1. Journal version in the Electronic Journal of Combinatorics, volume 23, issue 1, article P1.2, 2016. DOI 10.37236/4771. The last three sentences of the opening paragraph of Section Six on printed page twenty, immediately before the paragraph that introduces the periodicity conjecture.

## Definitions and assumptions

    The notation $x^\vartheta$ means the shortest word fixed by $\vartheta$ that has $x$ as a prefix. A pair is encoded by its letter and the table of the antimorphism's images of the letters in the order $0,1,2$. The map on finite words applies the letter table and reverses the result.
    
    The formal target uses one total computable query that takes a positive output index and a finite prefix of encoded input pairs. At each index the procedure presents input prefixes in order of increasing length starting with the empty prefix. The query can ask for more input. Its first returned pair must be the corresponding entry of the same normalized output directive, and a pair must be returned after finitely many queries for every valid input and every positive output index.

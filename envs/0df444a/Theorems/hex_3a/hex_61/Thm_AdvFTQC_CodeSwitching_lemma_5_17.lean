-- Prove2me | Theorems.hex_3a.hex_61.Thm_AdvFTQC_CodeSwitching_lemma_5_17
-- name    : AdvFTQC.CodeSwitching.lemma_5_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:09.406157+00:00
-- url     : https://prove2.me/theorems/3a61d1f4-ee9e-5eb1-a17d-5e275d5d2fe1
-- title:
--   Lemma 5.17 — the multiplicativity condition (36) passes from factor codes (37) to subsystem product codes
-- statement:
--   For $i\in[3]$ and $j\in[u]$ let $C^{i,j}$ be an $[[n_j,k_j]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}^{i,j}:\mathbb F_q^{k_j}\to C^{i,j}_Z/C^{i,j\perp}_X$. For $i\in[3]$ let $C^i=\bigotimes_{j\in[u]}C^{i,j}$ be the $[[|N|,|K|]]_q$ subsystem product code with product encoding map $\mathrm{Enc}^i:\mathbb F_q^K\oplus\mathbb F_q^{K'_i}\to(C^i_Z+C^{i\perp}_X)/(C^i_Z\cap C^{i\perp}_X)$, where $N=\prod_j[n_j]$ and $K=\prod_j[k_j]$. Assume that for every $j\in[u]$ and all $x_1,x_2\in\mathbb F_q^{k_j}$, $\mathrm{Enc}^{1,j}(x_1)*\mathrm{Enc}^{2,j}(x_2)\subseteq\mathrm{Enc}^{3,j}(x_1*x_2)$ (37). Then for all $x_1,x_2\in\mathbb F_q^K$, $\mathrm{Enc}^1(x_1,0^{K'_1})*\mathrm{Enc}^2(x_2,0^{K'_2})\subseteq\mathrm{Enc}^3(x_1*x_2,0^{K'_3})$.
--
--   **Formalization Note** The factor encodings have empty gauge register, so their cosets are cosets of $C^{i,j}_Z\cap C^{i,j\perp}_X=C^{i,j\perp}_X$, and (37) is `IsMultiplicativeTriple` of the factor codes. `IsProductEncoding` includes that the factor codes are non-subsystem with CSS encoding maps.
--
--   Differences from the source:
--   - encoding: (36), (37): products of cosets X ∗ Y = {x ∗ y} → IsMultiplicativeTriple, stated on every element of the two cosets; reason: elementwise statement of the set inclusion; with empty gauge register the coset modulus C_Z ∩ C_X^⊥ is C_X^⊥, as in (37)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.17, p. 60

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.17** (multiplicativity passes to subsystem products; arXiv:2608.16857v2, p. 60).
For `i ∈ [3]` and `j ∈ [u]` let `C^{i,j}` be an `[[n_j, k_j]]_q` CSS non-subsystem code with CSS
encoding map `Enc^{i,j} : F_q^{k_j} → C^{i,j}_Z / C^{i,j⊥}_X`. For `i ∈ [3]` let
`C^i = ⊗_{j ∈ [u]} C^{i,j}` be the `[[|N|, |K|]]_q` subsystem product code with product encoding
map `Enc^i : F_q^K ⊕ F_q^{K'_i} → (C^i_Z + C^{i⊥}_X)/(C^i_Z ∩ C^{i⊥}_X)`, where
`N = ∏_j [n_j]`, `K = ∏_j [k_j]`. Assume that for every `j ∈ [u]` and all `x₁, x₂ ∈ F_q^{k_j}`,
`Enc^{1,j}(x₁) ∗ Enc^{2,j}(x₂) ⊆ Enc^{3,j}(x₁ ∗ x₂)` (37). Then for all `x₁, x₂ ∈ F_q^K`,
`Enc^1(x₁, 0) ∗ Enc^2(x₂, 0) ⊆ Enc^3(x₁ ∗ x₂, 0)`. -/
theorem lemma_5_17 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : ℕ) (n k : Fin u → ℕ)
    (C : ∀ (_ : Fin 3) (j : Fin u), EncodedCode F (Fin (n j)) (Fin (k j)) Empty)
    {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
    (Cprod : ∀ i, EncodedCode F (∀ j, Fin (n j)) (∀ j, Fin (k j)) (K' i))
    (hprod : ∀ i, IsProductEncoding (C i) (Cprod i))
    (h37 : ∀ j, IsMultiplicativeTriple (C 0 j) (C 1 j) (C 2 j)) :
    IsMultiplicativeTriple (Cprod 0) (Cprod 1) (Cprod 2) := by sorry

end AdvFTQC.CodeSwitching

-- Prove2me | solution 1 for GlobalTheory.FlagAnti.eq_zero_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:37.050264+00:00
-- url     : https://prove2.me/submissions/674ed1b1-eedc-4103-8e89-6cdcc63f10e6

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_FlagAnti_anti_swap
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_FlagAnti_le_sum_of_injective
import Theorems.hex_6d.hex_61.Thm_GlobalTheory_FlagAnti_rename_swapAt_monomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
theorem solution (L : Pol ι N →ₗ[ℝ] ℝ)
    {k : ℕ} (hL : ∀ (τ : ι) (a b : Fin N), (b : ℕ) = a + 1 → ∀ P : Pol ι N, P.IsHomogeneous k →
      L (rename (swapAt τ a b) P) = -L P)
    (hk : k < dimFl ι N) {P : Pol ι N} (hP : P.IsHomogeneous k) : L P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg := hP (mem_support_iff.1 hm)
  have hsum : ∑ x, m x = k := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hsplit : ∑ τ : ι, ∑ i : Fin N, m (τ, i) = k := by
    rw [← Fintype.sum_prod_type']
    exact hsum
  have hlt : ∑ τ : ι, ∑ i : Fin N, m (τ, i) < ∑ _τ : ι, N * (N - 1) / 2 := by
    rw [hsplit, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    unfold dimFl at hk
    exact hk
  obtain ⟨τ, -, hτ⟩ := Finset.exists_lt_of_sum_lt hlt
  have hni : ¬ Function.Injective fun i : Fin N => m (τ, i) := fun hinj =>
    (le_sum_of_injective hinj).not_gt hτ
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin N, m (τ, a) = m (τ, b) ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, h, hne⟩ := hni
    exact ⟨a, b, h, hne⟩
  have hmon : (monomial m (coeff m P)).IsHomogeneous k := isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact hdeg)
  rcases lt_or_gt_of_ne hne with h | h
  · have e := anti_swap L hL τ h (monomial m (coeff m P)) hmon
    rw [rename_swapAt_monomial τ hab] at e
    linarith
  · have e := anti_swap L hL τ h (monomial m (coeff m P)) hmon
    rw [rename_swapAt_monomial τ hab.symm] at e
    linarith

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Polarisation.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:32:28.643681+00:00
-- url     : https://prove2.me/submissions/36b7dee9-9e44-49d6-8966-c58143cc00fd

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_CompanionTheory_Polarisation_coef_cnt
import Theorems.hex_9a.hex_f6.Thm_GlobalTheory_CompanionTheory_Polarisation_coef_of_degree_ne
import Theorems.hex_96.hex_c7.Thm_GlobalTheory_CompanionTheory_Polarisation_form_monomial
import Theorems.hex_0b.hex_2d.Thm_GlobalTheory_CompanionTheory_Polarisation_lin_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation
theorem solution (ι : Type) [Fintype ι] (D : ℕ) (F : (Fin (D + 1) → ι) → ℝ)
    (hF : ∀ (f : Fin (D + 1) → ι) (σ : Equiv.Perm (Fin (D + 1))), F (f ∘ σ) = F f) :
    ∃ Φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ,
      (∀ n : ι → ℝ, Φ (GlobalTheory.ArInt.lin n ^ (D + 1)) = ∑ f : Fin (D + 1) → ι, (∏ j, n (f j)) * F f) ∧
      ∀ (P : MvPolynomial ι ℝ) (d : ℕ), d ≠ D + 1 → P.IsHomogeneous d → Φ P = 0 := by
  refine ⟨form F, fun n => ?_, fun P d hd hP => ?_⟩
  · rw [lin_pow, map_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [form_monomial, coef_cnt F hF]
  · rw [P.as_sum, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hdeg : k.degree = d := by
      have := hP (mem_support_iff.1 hk)
      rw [Finsupp.degree_eq_weight_one]; exact this
    rw [form_monomial, coef_of_degree_ne F (by rw [hdeg]; exact hd), mul_zero]

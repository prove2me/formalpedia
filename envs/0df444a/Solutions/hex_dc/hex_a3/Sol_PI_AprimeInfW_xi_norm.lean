-- Prove2me | solution 1 for PI.AprimeInfW.xi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:45.371519+00:00
-- url     : https://prove2.me/submissions/5cb9c365-38ad-4c7d-b239-d47144b8d987

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Theorems.hex_c6.hex_11.Thm_PI_AprimeInfW_norm_sgn
import Theorems.hex_07.hex_7f.Thm_PI_AprimeInfW_norm_cpx_sq
import Theorems.hex_a9.hex_c3.Thm_PI_AprimeInfW_norm_inv_sqrt_two_sq
import Theorems.hex_36.hex_6f.Thm_PI_AprimeInfW_xi_SS
import Theorems.hex_ea.hex_3c.Thm_PI_AprimeInfW_xi_SU
import Theorems.hex_a3.hex_da.Thm_PI_AprimeInfW_xi_US
import Theorems.hex_20.hex_00.Thm_PI_AprimeInfW_xi_UU
import Theorems.hex_d5.hex_93.Thm_PI_AprimeInfW_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
namespace PI.AprimeInfW
theorem _root_.solution (hn : ∀ t, ∑ i, ∑ j, ‖H t i j‖ ^ 2 = ‖t‖ ^ 2) (z) :
    ∑ i, ∑ j, ‖xiF ε S eS eU H z i j‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  simp only [sum_split S eS eU, xi_SS, xi_SU, xi_US, xi_UU, norm_zero, norm_mul, norm_neg, norm_star,
    norm_sgn, Complex.norm_I, mul_pow, norm_inv_sqrt_two_sq, one_mul, mul_one]
  rw [norm_cpx_sq z.1, ← hn z.2]
  have hc : ∑ x : Fin m, ∑ y : Fin k, ‖cpx z.1 y x‖ ^ 2 = ∑ y : Fin k, ∑ x : Fin m, ‖cpx z.1 y x‖ ^ 2 :=
    Finset.sum_comm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hc]
  ring
end PI.AprimeInfW

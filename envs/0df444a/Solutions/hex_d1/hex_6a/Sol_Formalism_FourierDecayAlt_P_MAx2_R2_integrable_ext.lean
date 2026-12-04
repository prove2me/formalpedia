-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.integrable_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:06.492087+00:00
-- url     : https://prove2.me/submissions/fe7f21b2-811f-4929-900a-12f2ad64ecf7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (hτ : 1 ≤ τ) {f : S τ} (hf : Bd (-3) f) : Integrable (ext f.1) := by
  obtain ⟨C, hC, h⟩ := hf
  have hm : AEStronglyMeasurable (ext f.1) (volume : Measure (E 0)) := by
    have : ext f.1 = (Qset 0 τ).indicator (ext f.1) := by
      funext x; by_cases hx : x ∈ Qset 0 τ <;> simp [ext, hx]
    rw [this, aestronglyMeasurable_indicator_iff (Qset_open 0 τ).measurableSet]
    exact (f.2 : ContDiffOn ℝ sm (ext f.1) _).continuousOn.aestronglyMeasurable (Qset_open 0 τ).measurableSet
  have hi : Integrable (fun x : E 0 => (1 + ‖x‖) ^ (-(3 : ℝ))) := integrable_one_add_norm (by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]; norm_num)
  refine (hi.const_mul (8 * C)).mono' hm (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Qset 0 τ
  · rw [ext_of_mem _ hx]
    refine (h ⟨x, hx⟩).trans ?_
    have h1 : 1 ≤ ‖x.2‖ := one_le hτ ⟨x, hx⟩
    have h2 : ‖x‖ = ‖x.2‖ := by
      rw [Prod.norm_def, Subsingleton.elim x.1 0, norm_zero, max_eq_right (norm_nonneg _)]
    rw [h2, show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    show C * ‖x.2‖ ^ (-3 : ℤ) ≤ 8 * C * (1 + ‖x.2‖) ^ (-3 : ℤ)
    have h3 : ‖x.2‖ ^ (-3 : ℤ) ≤ 8 * (1 + ‖x.2‖) ^ (-3 : ℤ) := by
      rw [zpow_neg, zpow_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + ‖x.2‖) ^ 3 ≤ (2 * ‖x.2‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      norm_cast
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hC]
  · simp only [ext, hx, dif_neg, not_false_eq_true, norm_zero]; positivity
end Formalism.FourierDecayAlt.P.MAx2.R2

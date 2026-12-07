-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.dd_sq_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:24:07.827226+00:00
-- url     : https://prove2.me/submissions/34b2bf0e-7ee2-44c3-8d5f-7162a39f8ac2

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_49.hex_72.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_pos
import Theorems.hex_e6.hex_a2.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_dd
import Theorems.hex_33.hex_ac.Thm_GlobalTheory_CompanionTheory_GodementFE_wt_vol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution : Integrable fun u : ℂ => dd u ^ 2 := by
  have h := wt_vol (1 / 2) (by norm_num) (by norm_num)
  refine h.mono' (by have := continuous_dd; fun_prop) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [Real.norm_of_nonneg (by have := dd_pos z; positivity), pow_two]
  refine mul_le_mul_of_nonneg_right ?_ (dd_pos z).le
  have e : (2 * (1 / 2 : ℝ) - 2) = -1 := by norm_num
  rw [e, Real.rpow_neg_one]
  unfold dd
  exact inv_anti₀ hzp (by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z])
end GlobalTheory.CompanionTheory.GodementFE

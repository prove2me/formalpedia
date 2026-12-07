-- Prove2me | solution 2 for UpperTheory.Esk.HyperbolicBallVolume.rp_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:28:10.314453+00:00
-- url     : https://prove2.me/submissions/2a7b20c8-c68e-49d2-9762-d916ba841bac

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_23.hex_32.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicBallVolumeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicBallVolume
open UpperTheory.Esk
theorem solution {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {k : ℕ} (hk : 4 ≤ k) : t ^ ((k : ℝ) / 2) ≤ t ^ 2 := by 
  have h2 : (2 : ℝ) ≤ (k : ℝ) / 2 := by
    have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [← Real.rpow_natCast t 2]
  rcases h0.eq_or_lt with rfl | ht
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge ht h1 h2

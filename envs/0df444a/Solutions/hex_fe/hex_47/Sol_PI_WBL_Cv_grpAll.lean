-- Prove2me | solution 1 for PI.WBL.Cv.grpAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:57.098133+00:00
-- url     : https://prove2.me/submissions/9362d287-3cff-4655-a637-951958124b75

import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_2b.hex_8e.Thm_PI_WBL_Cv_n_inv
import Theorems.hex_68.hex_1a.Thm_PI_WBL_Cv_uw_inv
import Theorems.hex_39.hex_4c.Thm_PI_WBL_Cv_uw_mul
import Theorems.hex_f5.hex_60.Thm_PI_WBL_Cv_conj_n

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.Cv
theorem _root_.solution : GrpAll := by
  intro k r z
  unfold GrpF
  refine ⟨fun a ha b hb => uh_mul ha hb, fun a ha => uh_inv ha, fun a ha => uw_inv ha,
    fun a ha => n_inv ha, fun h hh n hn => conj_n hh hn, fun h hh n hn => ?_,
    fun a ha b hb => uw_mul ha hb⟩
  have h1 := conj_n (uw_inv hh) hn
  have hU : h ∈ UH (Hpk k r) := by
    unfold UWset at hh
    exact hh.1
  obtain ⟨hinv1, -, -⟩ := uh_inv hU
  have hdet : IsUnit h.det := Matrix.isUnit_det_of_right_inverse hinv1
  rwa [Matrix.nonsing_inv_nonsing_inv h hdet] at h1
end PI.WBL.Cv

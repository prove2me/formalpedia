-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_res_iff_model_cb93a69307e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:50.098273+00:00
-- url     : https://prove2.me/submissions/212b24a3-d1ce-4a92-801c-78409b0240e1

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace DegreesQ
theorem _root_.solution (hI : IntBridge.Statement) :
    DegreeGenericRes.Statement ↔ DegreesQModel.Statement := by
  constructor
  · intro h K _ _ ι _ P e L hP hL hR
    rw [hI K ι P e L hP hL hR]
    exact h K ι P e L hP hL hR
  · intro h K _ _ ι _ P e L hP hL hR
    rw [← hI K ι P e L hP hL hR]
    exact h K ι P e L hP hL hR
end DegreesQ
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter

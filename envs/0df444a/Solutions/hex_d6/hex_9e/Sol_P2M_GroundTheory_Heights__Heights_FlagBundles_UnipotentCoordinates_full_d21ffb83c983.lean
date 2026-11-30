-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_UnipotentCoordinates_full_d21ffb83c983
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:56:01.420658+00:00
-- url     : https://prove2.me/submissions/d42e65b8-a7a6-4796-8847-3374846b93fa

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
import Theorems.hex_95.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170
import Theorems.hex_fe.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace UnipotentCoordinates
theorem _root_.solution : UnipotentCoordinates.Statement :=
  ⟨fun _ _ _ a m l h => unipotent_pluckerCoord_eq a m l h,
    fun R _ N => unipotent_pluckerCoord_adjoin R N⟩
end UnipotentCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles

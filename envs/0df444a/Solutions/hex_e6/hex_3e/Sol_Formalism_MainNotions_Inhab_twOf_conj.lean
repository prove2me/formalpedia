-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twOf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:20.989098+00:00
-- url     : https://prove2.me/submissions/fcf403d6-fb3c-494b-a091-c284c8d7f2d5

import Definitions.hex_3e.hex_05.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraF
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_68.hex_d7.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
import Theorems.hex_f2.hex_77.Thm_Formalism_MainNotions_Inhab_resCharW_conjW
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {R : Ranks} (H : Host R) (sc : Scale) (w) :
    twOf H sc ((@placesOf H.E _ _ H.cmStar).conj w) = twOf H sc w := by
  letI := H.cmStar
  unfold twOf
  have h : (placesOf H.E).resChar ((placesOf H.E).conj w) = (placesOf H.E).resChar w := resCharW_conjW w
  rw [h]
end Formalism.MainNotions.Inhab

-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.forms_rank_of_class_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:27.843919+00:00
-- url     : https://prove2.me/submissions/f12e1ca7-6b83-4bd1-8ec4-0f285895bffa

import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Theorems.hex_20.hex_84.Thm_Formalism_MainNotions_Gaps_CC_class_number_of_class_data
import Theorems.hex_02.hex_c3.Thm_Formalism_MainNotions_Gaps_CC_trivial_stabilisers_of_step_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f4.hex_1c.Thm_Formalism_MainNotions_StandardLattice_level_rank_of_trivial_stabilisers
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {D : D7}
namespace Formalism.MainNotions.Gaps.CC
theorem _root_.solution (X : ClsTie D) (Lv : LevelData D) (hst : ∀ u, (D.mem u).C.StabZero) : Conclusion4f D Lv :=
  level_rank_of_trivial_stabilisers D Lv (trivial_stabilisers_of_step_zero Lv hst) (class_number_of_class_data X Lv)
end Formalism.MainNotions.Gaps.CC

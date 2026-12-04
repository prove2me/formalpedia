-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.hostGenusIn_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:16:11.209683+00:00
-- url     : https://prove2.me/submissions/7dcedde0-2264-4865-bb1f-624a2f100216

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Theorems.hex_a5.hex_b5.Thm_Formalism_MainNotions_Gaps_CC_host_sig
import Theorems.hex_16.hex_e6.Thm_Formalism_MainNotions_Gaps_CC_host_fix
import Theorems.hex_68.hex_66.Thm_Formalism_MainNotions_Gaps_CC_host_theta
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_Gaps_CC_Surj_genusIn_of_core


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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.CC
theorem _root_.solution (hc : Surj.WACore) : HostGenusIn := fun H _ =>
  letI := H.cmStar
  Surj.genusIn_of_core hc (conjF H) (host_sig H) (host_fix H) (host_theta H)
end Formalism.MainNotions.Gaps.CC

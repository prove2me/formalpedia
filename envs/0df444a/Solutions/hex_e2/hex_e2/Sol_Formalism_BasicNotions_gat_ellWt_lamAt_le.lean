-- Prove2me | solution 1 for Formalism.BasicNotions.gat_ellWt_lamAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:59:17.226048+00:00
-- url     : https://prove2.me/submissions/03f0fb20-e78f-4b13-9144-036439787447

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_43.hex_4a.Thm_Formalism_BasicNotions_gat_ellWt_le
import Theorems.hex_58.hex_fa.Thm_Formalism_BasicNotions_ellWt_lamAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.BasicNotions
theorem _root_.solution (P : ParameterChoice' D L) (T : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (v : Fin (D.gat u w h).P.nV)
    (s : Fin ((D.gat u w h).P.n' v)) :
    (ellWt (lamAt ((D.gat u w h).P.lam0 v) s) : ℝ) ≤ 3 * L.sc.a := by
  rw [ellWt_lamAt]
  exact gat_ellWt_le P T u w h v s
end Formalism.BasicNotions

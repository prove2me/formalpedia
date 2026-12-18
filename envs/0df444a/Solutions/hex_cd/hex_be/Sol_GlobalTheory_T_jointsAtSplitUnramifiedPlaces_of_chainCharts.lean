-- Prove2me | solution 1 for GlobalTheory.T.jointsAtSplitUnramifiedPlaces_of_chainCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:39:32.756173+00:00
-- url     : https://prove2.me/submissions/2a110302-36cf-418c-9ff1-4f1248a24194

import Mathlib
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtSplitUnramifiedPlacesOfChainCharts
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_ba.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtSplitUnramifiedPlacesOfChainChartsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_aa.hex_4a.Thm_GlobalTheory_TwV_jointsAt_of_jIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Dx cX} (t : KerEntTied ex) (μ : D.what₂.Tup), G.LatTied hT Gi Gl → (∀ u, Nonempty (JIn t u μ)) → GlobalTheory.TwV.JointsAt t μ := by
  first | exact @GlobalTheory.TwV.jointsAt_of_jIn | exact GlobalTheory.TwV.jointsAt_of_jIn | (intros; apply GlobalTheory.TwV.jointsAt_of_jIn <;> assumption)
end _root_.GlobalTheory.T

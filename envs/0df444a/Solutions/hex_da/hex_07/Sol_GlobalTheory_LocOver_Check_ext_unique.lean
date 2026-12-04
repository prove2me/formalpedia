-- Prove2me | solution 1 for GlobalTheory.LocOver.Check.ext_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:32.422892+00:00
-- url     : https://prove2.me/submissions/ee3cca81-159d-44d1-9a01-a39f2ba76bd7

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
variable {D : D7}
namespace GlobalTheory.LocOver.Check
theorem _root_.solution (p : PlF D) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (g g' : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p)
    (h : Ext p γ g) (h' : Ext p γ g') : g = g' := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on_range (span_baseChange_eq_top p) fun x => ?_
  exact (h x).trans (h' x).symm
end GlobalTheory.LocOver.Check

-- Prove2me | solution 1 for PositivityTheory.ThKG.Leaves.keyB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:32.652759+00:00
-- url     : https://prove2.me/submissions/b5cacf32-4e46-4097-8352-8c05d3f75325

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
import Theorems.hex_6d.hex_92.Thm_PositivityTheory_ThKG_keyB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
namespace PositivityTheory.ThKG.Leaves
theorem _root_.solution : ∃ e₁ e₂ s, KeyB e₁ e₂ s := keyB_of L.evZero L.evCone L.stabEx L.ctBigZero L.ctSmallCone L.locB L.leviEx
end PositivityTheory.ThKG.Leaves

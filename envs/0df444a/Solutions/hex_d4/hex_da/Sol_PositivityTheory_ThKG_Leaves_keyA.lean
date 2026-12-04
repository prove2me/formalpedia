-- Prove2me | solution 1 for PositivityTheory.ThKG.Leaves.keyA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:52:58.091243+00:00
-- url     : https://prove2.me/submissions/aaf017a0-85ca-4d6c-9234-6e842528a84c

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
import Theorems.hex_74.hex_49.Thm_PositivityTheory_ThKG_keyA_of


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
theorem _root_.solution : ∃ e₁ e₂ s, KeyA e₁ e₂ s :=
  keyA_of L.evZero L.evCone L.stabEx L.ctSmallZero L.ctBigCone L.locA L.leviEx L.anAll L.matchEx
end PositivityTheory.ThKG.Leaves

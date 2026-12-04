-- Prove2me | solution 1 for PositivityTheory.ThKEst.dom_of_domSoU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:08.830285+00:00
-- url     : https://prove2.me/submissions/889695f4-6023-47a8-a9e5-b4dec07a6a78

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hD : DomSoU) {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E}
    {om : Rep σ X W} {r s r' s' : ℕ} (hp : IsPair B M χX χW om r s r' s') : Dom M om (soFin B M) := by
  obtain ⟨k, hk⟩ := hD F E σ B n d X W M χX χW om r s r' s' hp
  intro φ hφ
  obtain ⟨p, G, hpc, hG, hGi, hb⟩ := hk φ hφ
  exact ⟨p, k, G, hpc, hG, hGi, hb⟩
end PositivityTheory.ThKEst

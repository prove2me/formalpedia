-- Prove2me | solution 1 for PositivityTheory.ThKR.exists_isTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:41.480612+00:00
-- url     : https://prove2.me/submissions/e01355c5-7376-4710-976f-7c5e5c7ac659

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Definitions.hex_b6.hex_87.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelParMod
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Definitions.hex_53.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LintegralLeOfCover
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Theorems.hex_ad.hex_1d.Thm_PositivityTheory_ThKEst_Sieg_exists_torus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) :
    ∃ a, IsTorus σ J X Y a := by
  obtain ⟨a, h1, h2, h3, h4⟩ := exists_torus h hJ hW
  exact ⟨a, ⟨h1, h2, h3, fun t => (h4 t).1, fun t => (h4 t).2.1, fun t => (h4 t).2.2⟩⟩
end PositivityTheory.ThKR

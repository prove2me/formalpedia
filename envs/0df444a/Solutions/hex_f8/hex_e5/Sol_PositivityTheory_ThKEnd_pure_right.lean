-- Prove2me | solution 1 for PositivityTheory.ThKEnd.pure_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:59.942476+00:00
-- url     : https://prove2.me/submissions/32b4d067-43f5-4df2-a192-79f4bf548e76

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_a8.hex_e3.Thm_PositivityTheory_ThKEnd_isCT_right
import Theorems.hex_21.hex_8e.Thm_PositivityTheory_ThKEnd_hasLaw_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKEnd
theorem _root_.solution {χ : Chr F E} {z : ℝ} {f : UA σ W.J → ℂ} (h : Pure W χ z f) (k : UA σ W.J) : Pure W χ z fun x => f (x * k) := by
  obtain ⟨d₁, W₁, H, c, h1, h2, h3⟩ := h
  exact ⟨d₁, W₁, H, _, h1, isCT_right h2 k, hasLaw_right h3 k⟩
end PositivityTheory.ThKEnd

-- Prove2me | solution 1 for PositivityTheory.ThKEnd.pure_reS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:13.206663+00:00
-- url     : https://prove2.me/submissions/bb54919a-c2e3-44ac-b2ca-b8583a2668f8

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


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
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKEnd
theorem _root_.solution {d : ℕ} {W W' : Spc F E d} {χ : Chr F E} {z : ℝ} {f : UA σ W.J → ℂ} (h : Pure W χ z f) :
    Pure (reS W W') χ z f := by
  obtain ⟨d₁, W₁, K, c, h1, h2, h3⟩ := h
  exact ⟨d₁, W₁, K, c, ⟨h1.rank, h1.xx, h1.yy, h1.xy, h1.orth, h1.gram, h1.nondeg⟩, h2, h3⟩
end PositivityTheory.ThKEnd

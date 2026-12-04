-- Prove2me | solution 1 for PositivityTheory.ThKG.alg_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:23.648367+00:00
-- url     : https://prove2.me/submissions/854df456-8575-418f-a67b-aa95ee144399

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf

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
namespace PositivityTheory.ThKG
theorem _root_.solution {C₀ C₁ C₂ s l x y c : ℂ} (h : C₀ ≠ 0) (e : C₂ * s * l * x = c * y) :
    C₂ * C₁ / C₀ * s * l * (C₀ * x) = c * (C₁ * y) := by
  field_simp
  linear_combination C₁ * e
end PositivityTheory.ThKG

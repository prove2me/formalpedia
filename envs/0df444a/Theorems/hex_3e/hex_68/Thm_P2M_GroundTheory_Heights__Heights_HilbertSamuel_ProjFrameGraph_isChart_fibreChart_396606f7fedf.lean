-- Prove2me | Theorems.hex_3e.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_isChart_fibreChart_396606f7fedf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_isChart_fibreChart_396606f7fedf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:26:14.112878+00:00
-- url     : https://prove2.me/theorems/3e6854ae-96d1-44cc-9caa-d47e806122c5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph is Chart fibre Chart 396606f7fedf: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph is Chart fibre Chart 396606f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph is Chart fibre Chart 396606f7fedf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph is Chart fibre Chart 396606f7fedf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L63-L71

import Mathlib
import Definitions.hex_74.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraphDeg
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_3c.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ProjFrameGraphChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGraph
variable {κ : Type} {D : ℕ}
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_isChart_fibreChart_396606f7fedf {x : Ix κ → Ω} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
    [Fintype κ] {g : (Σ k, ι₂ k) → MRing (GlobalTheory κ)}
    (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := ι₂)) (graphIdeal (coordIdeal ℤ x) g)) (j : κ) (hj : x ⟨(), j⟩ ≠ 0) :
    IsChart (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) (fibreChart (ι₂ := ι₂) j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameGraph».«isChart_fibreChart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_isChart_fibreChart_396606f7fedf

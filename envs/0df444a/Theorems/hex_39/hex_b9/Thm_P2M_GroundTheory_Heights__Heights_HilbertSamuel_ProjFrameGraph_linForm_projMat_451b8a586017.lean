-- Prove2me | Theorems.hex_39.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:13.201096+00:00
-- url     : https://prove2.me/theorems/39b91d0e-fa79-5c1c-8cfc-f67a251e4a58
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph lin Form proj Mat 451b8a586017: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph lin Form proj Mat 451b8a586017
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph lin Form proj Mat 451b8a586017 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph lin Form proj Mat 451b8a586017 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L16-L24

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017 [Fintype κ] (e : Fin (D + 1) → Ix κ) (k : Fin (D + 1)) :
    linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e) ⟨(), k⟩ = X (e k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameGraph».«linForm_projMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017

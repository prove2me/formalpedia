-- Prove2me | Theorems.hex_13.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_det_le_a1a80dce737b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_det_le_a1a80dce737b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:04.695017+00:00
-- url     : https://prove2.me/theorems/13b85f50-3b3e-53df-8d72-31e75b08ec32
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change det le a1a80dce737b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change det le a1a80dce737b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change det le a1a80dce737b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change det le a1a80dce737b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L75-L88

import Mathlib
import Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockMeasureChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory Matrix
  SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_det_le_a1a80dce737b {r : ℕ} {G G' : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsHermitian) (hG' : G'.PosSemidef) {c : ℝ}
    (h : ∀ a, a ⬝ᵥ (G' *ᵥ a) ≤ c * (a ⬝ᵥ (G *ᵥ a))) : G'.det ≤ c ^ r * G.det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockMeasureChange».«det_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_det_le_a1a80dce737b

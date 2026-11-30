-- Prove2me | Theorems.hex_3b.hex_1f.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_lint
-- name    : ReciprocityTheory.L2DbarEstimates.Y.fn_lint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T15:52:19.006628+00:00
-- url     : https://prove2.me/theorems/3b1f12d5-ecd5-4e1a-bdc4-33de173aebc6
-- title:
--   Y: fn lint
-- statement:
--   The Y construction uses the fn lint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/FlatNullB.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/FlatNullB.lean#L94-L102

import Definitions.hex_2c.hex_5f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatNullA
import Definitions.hex_82.hex_f0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatNullB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas Set
open scoped ContDiff ENNReal
noncomputable section
universe u
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ}

theorem ReciprocityTheory.L2DbarEstimates.Y.fn_lint (i : ι) {φ : Y → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in (A.chart i).source, φ x ∂A.mu =
      ∫⁻ v in (A.chart i).target, fnRho A i v * φ ((A.chart i).symm v) := by sorry

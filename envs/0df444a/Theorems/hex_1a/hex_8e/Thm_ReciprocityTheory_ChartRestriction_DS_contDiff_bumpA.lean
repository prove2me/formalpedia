-- Prove2me | Theorems.hex_1a.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_contDiff_bumpA
-- name    : ReciprocityTheory.ChartRestriction.DS.contDiff_bumpA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:03:58.972587+00:00
-- url     : https://prove2.me/theorems/1a8e1ad5-d3cc-52bb-9c24-bbbb23a3d63d
-- title:
--   DS: cont Diff bump A
-- statement:
--   The DS construction uses the cont Diff bump A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L262-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L262-L262

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.contDiff_bumpA (δ : ℝ) : ContDiff ℝ ∞ (bumpA (n := n) δ) := by sorry

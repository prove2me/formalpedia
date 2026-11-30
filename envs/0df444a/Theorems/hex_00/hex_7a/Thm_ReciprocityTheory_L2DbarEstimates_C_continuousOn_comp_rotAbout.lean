-- Prove2me | Theorems.hex_00.hex_7a.Thm_ReciprocityTheory_L2DbarEstimates_C_continuousOn_comp_rotAbout
-- name    : ReciprocityTheory.L2DbarEstimates.C.continuousOn_comp_rotAbout
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:20:00.754684+00:00
-- url     : https://prove2.me/theorems/007a4286-07f2-4805-9640-f9e0605432ac
-- title:
--   C: continuous On comp rot About
-- statement:
--   The C construction uses the continuous On comp rot About property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L75-L81

import Definitions.hex_6e.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Circle
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

theorem ReciprocityTheory.L2DbarEstimates.C.continuousOn_comp_rotAbout {n : ℕ} {c : V n} {R : ℝ} {u : V n → ℂ}
    (hu : DifferentiableOn ℂ u (ball c R)) (s : Set ℝ) :
    ContinuousOn (fun p : ℝ × V n => u (rotAbout c (Complex.exp ((p.1 : ℂ) * I)) p.2))
      (s ×ˢ ball c R) := by sorry

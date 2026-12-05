-- Prove2me | Theorems.hex_1e.hex_c8.Thm_Kyprianou_Ch08_StageB_boundedFixedPointVariationUnderContractionV1
-- name    : Kyprianou.Ch08.StageB.boundedFixedPointVariationUnderContractionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:08:20.416357+00:00
-- url     : https://prove2.me/theorems/1ec847e0-50c6-55b6-8c7e-3ef74a1afe0b
-- title:
--   Variation bound for the fixed point of a strict contraction
-- statement:
--   For a contraction that reduces both the supremum norm and total variation by a factor below one, a bounded solution of the additive fixed-point equation has variation at most the forcing variation divided by one minus the contraction factor.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedFixedPointVariationUnderContractionV1 (T : (ℝ → ℝ) → ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hNorm : ∀ (g : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, |g x| ≤ L) →
      ∀ x, |T g x| ≤ r*L)
    (hLip : ∀ (g h : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, |g x-h x| ≤ L) →
      ∀ x, |T g x - T h x| ≤ r*L)
    (hTV : ∀ (g : ℝ → ℝ) (L V : ℝ), 0 ≤ L → 0 ≤ V → (∀ x, |g x| ≤ L) →
      eVariationOn g univ ≤ ENNReal.ofReal V → eVariationOn (T g) univ ≤ ENNReal.ofReal (r*V))
    (B Z : ℝ → ℝ) (L M V : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hB : ∀ x, |B x| ≤ L) (hZ : ∀ x, |Z x| ≤ M)
    (hBV : eVariationOn B univ ≤ ENNReal.ofReal V)
    (hEq : Z = B + T Z) :
    eVariationOn Z univ ≤ ENNReal.ofReal (V/(1-r)) := by sorry

-- Prove2me | Theorems.hex_36.hex_b3.Thm_PrimeGap186_physical_outer_component_bounds
-- name    : PrimeGap186.physical_outer_component_bounds
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:17:43.760133+00:00
-- url     : https://prove2.me/theorems/36b38f8a-0859-5edf-a2bf-da49cfee0d27
-- title:
--   Outer root and face bounds for both source orders
-- statement:
--   For each row of the two outer tables, the source root and face components divided by the reference mass are bounded by their respective tabulated entries in units of 10⁻¹⁸.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem physical_outer_component_bounds :
  (∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
    PrimeGap186.physicalSourceOuterRoot 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceOuterRoot 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) := by sorry

end PrimeGap186

-- Prove2me | Theorems.hex_17.hex_5e.Thm_Kakeya_volume_biUnion_closedBall_image_le
-- name    : Kakeya.volume_biUnion_closedBall_image_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:41:04.99333+00:00
-- url     : https://prove2.me/theorems/175e4d0f-6764-5092-9a2b-4c3c33bd1062
-- title:
--   volume biUnion closedBall image le — Area of a neighbourhood of a subset of a segment.  If `A ⊆ ℝ` parametrises a subset of the
-- statement:
--   **Area of a neighbourhood of a subset of a segment.**  If `A ⊆ ℝ` parametrises a subset of the
--   segment `t ↦ a + t • dirFi2 θ`, then for `r ≥ 0` its `r`-neighbourhood has area at least
--   `2 r · |A|` (and the statement is also true for `r < 0`, both sides being zero).  No boundedness of
--   `A` is needed.
--
--   **Formalization Note** This is the `Kakeya.volume_biUnion_closedBall_image_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 185–239. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

theorem Kakeya.volume_biUnion_closedBall_image_le (θ : ℝ) (a : Fin 2 → ℝ) (A : Set ℝ) (r : ℝ) :
    2 * ENNReal.ofReal r * volume A
      ≤ volume (⋃ s ∈ A, Metric.closedBall (a + s • dirFi2 θ) r) := by sorry

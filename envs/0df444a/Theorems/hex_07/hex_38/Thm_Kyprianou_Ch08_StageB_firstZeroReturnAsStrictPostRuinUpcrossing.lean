-- Prove2me | Theorems.hex_07.hex_38.Thm_Kyprianou_Ch08_StageB_firstZeroReturnAsStrictPostRuinUpcrossing
-- name    : Kyprianou.Ch08.StageB.firstZeroReturnAsStrictPostRuinUpcrossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:46:45.940665+00:00
-- url     : https://prove2.me/theorems/0738cc2b-6532-5e2c-bd41-ae43e1a5fd9b
-- title:
--   Exact zero return equals strict upward passage after ruin
-- statement:
--   For a right-continuous reserve path with left limits and no positive jumps, suppose a time with strictly negative reserve precedes every positive-time zero, and every zero is followed immediately by strictly positive values. Then the first actual return to zero equals the first strict upward crossing of zero after that negative-reserve time, including the case when no return occurs.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.firstZeroReturnAsStrictPostRuinUpcrossing (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hDeparture : ∀ t, f t = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (t + u))
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0} =
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u} := by sorry

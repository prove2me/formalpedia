-- Prove2me | Theorems.hex_39.hex_cc.Thm_Kyprianou_Ch06_Bridges_tendstoUniqueCompletedMaximiserV2
-- name    : Kyprianou.Ch06.Bridges.tendstoUniqueCompletedMaximiserV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:00:37.831522+00:00
-- url     : https://prove2.me/theorems/39cc9db1-d853-5ca8-82e3-d92cf411e538
-- title:
--   Convergence of near-maximising observations to the unique completed-graph epoch
-- statement:
--   The observation epochs all lie in the compact interval from zero to the observation horizon. Every cluster point is a completed-graph maximiser: for each positive epsilon, use frequent occurrence within its epsilon-ball and eventual near-maximal function values to select a common observation. The assumed uniqueness forces every cluster point to equal the specified epoch. Compactness then yields convergence of the entire sequence. This argument handles a supremum attained only through a left limit without imposing continuity.
-- source:
--   Kyprianou (2006), Theorem 6.16, pp.158–168

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Near-maximising observation epochs converge to the unique completed-graph
maximiser, even when the supremum occurs only at a left limit. -/
theorem Kyprianou.Ch06.Bridges.tendstoUniqueCompletedMaximiserV2 (X : NNReal → Real) (e G : NNReal) (high : Real)
    (u : Nat → NNReal) (hu : ∀ n, u n ≤ e)
    (hval : Tendsto (fun n => X (u n)) atTop (𝓝 high))
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ high - eps < X v) → r = G) :
    Tendsto u atTop (𝓝 G) := by
  sorry

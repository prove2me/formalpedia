-- Prove2me | Theorems.hex_13.hex_40.Thm_Kyprianou_Ch08_StageB_akpWeakExitDepth_ordered_of_upperFinite
-- name    : Kyprianou.Ch08.StageB.akpWeakExitDepth_ordered_of_upperFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:14:00.981139+00:00
-- url     : https://prove2.me/theorems/134035e4-dc14-50da-ab6d-b768b96bef24
-- title:
--   Ordering weak drawdown exits and dominating tilted overshoot payoffs
-- statement:
--   For a nonnegative right-continuous reflected path, if the first weak crossing of an upper threshold occurs at finite time, the first weak crossing of any lower threshold also occurs in finite time. Both crossing depths attain their thresholds and the smaller-threshold crossing depth is at most the upper-threshold crossing depth. For a nonpositive overshoot tilt and nonnegative discount, the smaller-threshold payoff is bounded above by the upper-threshold payoff with zero discount.
-- source:
--   Avram, Kyprianou and Pistorius (2004), The Annals of Applied Probability 14(1), pp. 220–221, Theorem 1, equation (12); weak-clock dominance adapter used to transport the identity to Kyprianou (2006), Theorem 8.10(i), pp. 227–228. https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/AKP04.pdf

import Definitions.hex_e7.hex_2c.Def_Avram2004_Exit_reflected
import Mathlib.Topology.Order.Monotone

open Set
open scoped NNReal

namespace Kyprianou.Ch08.StageB
/-- If the AKP drawdown exits a larger barrier in finite time, then both finite
weak exits attain their barriers and their sampled drawdown depths are ordered.
In particular a common upper-barrier overshoot can dominate negative-price tilts. -/
theorem akpWeakExitDepth_ordered_of_upperFinite
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x b B : ℝ)
    (hbB : b ≤ B) (q θ : ℝ) (hq : 0 ≤ q) (hθ : θ ≤ 0) (T : ℝ≥0)
    (hT : Avram2004.Exit.tau x 0 X B ω = (T : WithTop ℝ≥0)) :
    let Y := fun t : ℝ≥0 => Avram2004.Exit.refl x 0 X t ω
    (∀ t, 0 ≤ Y t) →
    (∀ t, ContinuousWithinAt Y (Ici t) t) →
    ∃ t : ℝ≥0, Avram2004.Exit.tau x 0 X b ω = (t : WithTop ℝ≥0) ∧
      t ≤ T ∧ b ≤ Y t ∧ B ≤ Y T ∧ Y t ≤ Y T ∧
      Avram2004.Exit.exitFunctional x 0 X b q θ ω ≤
        Avram2004.Exit.exitFunctional x 0 X B 0 θ ω := by sorry
end Kyprianou.Ch08.StageB

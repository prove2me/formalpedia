-- Prove2me | Theorems.hex_20.hex_d4.Thm_PvsNP_event_mass_difference_le_of_pointwise_domination
-- name    : PvsNP.event_mass_difference_le_of_pointwise_domination
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:34:21.265833+00:00
-- url     : https://prove2.me/theorems/20d4abb9-a1ca-4d10-84f0-bfe00c551049
-- title:
--   Relative lower bounds on leaf masses bound every event error
-- statement:
--   Two real mass assignments on a finite outcome set each sum to one. The baseline assigns nonnegative masses. If every observed mass is at least one minus a nonnegative loss times the corresponding baseline mass, the absolute difference in masses of every event is at most the loss.
-- source:
--   Event comparison for finite adaptive-query transcript distributions.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem PvsNP.event_mass_difference_le_of_pointwise_domination {Outcome : Type*}
    [DecidableEq Outcome] (outcomes event : Finset Outcome) (inside : event ⊆ outcomes)
    (base observed : Outcome → ℝ) (loss : ℝ) (lossNonneg : 0 ≤ loss)
    (baseNonneg : ∀ i ∈ outcomes, 0 ≤ base i)
    (baseTotal : ∑ i ∈ outcomes, base i = 1)
    (observedTotal : ∑ i ∈ outcomes, observed i = 1)
    (lower : ∀ i ∈ outcomes, (1 - loss) * base i ≤ observed i) :
    |(∑ i ∈ event, observed i) - ∑ i ∈ event, base i| ≤ loss := by sorry

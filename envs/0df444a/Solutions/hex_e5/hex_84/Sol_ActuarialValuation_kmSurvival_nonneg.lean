-- Prove2me | solution 1 for ActuarialValuation.kmSurvival_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T11:26:18.500684+00:00
-- url     : https://prove2.me/submissions/a9ff7957-8d6c-43c8-907a-c52e631fb4f2

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Definitions.hex_46.hex_ac.Def_actuarial_kmSurvivalFactor
import Definitions.hex_e7.hex_33.Def_actuarial_kmSurvival

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (r d : ℕ → ℝ) (n : ℕ)
    (h : ∀ t ∈ Finset.range n, 0 ≤ kmSurvivalFactor (d t) (r t)) :
    0 ≤ kmSurvival r d n := by
  unfold kmSurvival
  exact Finset.prod_nonneg fun t ht => h t ht

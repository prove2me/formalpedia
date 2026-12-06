-- Prove2me | Theorems.hex_1e.hex_a9.Thm_PvsNP_periodic_counter_first_crossing_delayed_by_drift_increment
-- name    : PvsNP.periodic_counter_first_crossing_delayed_by_drift_increment
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:47:00.587693+00:00
-- url     : https://prove2.me/theorems/1ea9d4a3-d4b7-54bc-b42a-3a2ced7c5b35
-- title:
--   A periodic counter first crosses in the same phase after one added drift increment
-- statement:
--   An integer trajectory adds an offset depending on the phase and loses d units per completed cycle of length p, where p is positive. Suppose it first reaches a nonpositive value at time t. Increase the initial height by d and suppose the new first cycle stays positive. Then its first nonpositive value occurs at exactly t+p, with the same phase as the old crossing.
-- source:
--   Axis returns and exact affine rounds for two native marker heads, section Why a polynomial-size table suffices for individual returns, recorded-diagonal-two-marker-affine-rounds.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.periodic_counter_first_crossing_delayed_by_drift_increment (period t : ℕ) (positive : 0 < period) (start decrement : ℤ) (offset : ℕ → ℤ)
    (initialCycle : ∀ j < period, 0 <
      start + decrement + (j / period : ℕ) * (-decrement) + offset (j % period))
    (before : ∀ j < t, 0 < start + (j / period : ℕ) * (-decrement) + offset (j % period))
    (hit : start + (t / period : ℕ) * (-decrement) + offset (t % period) ≤ 0) :
    (∀ j < t + period, 0 <
      start + decrement + (j / period : ℕ) * (-decrement) + offset (j % period)) ∧
    start + decrement + ((t + period) / period : ℕ) * (-decrement) +
      offset ((t + period) % period) ≤ 0 ∧ (t + period) % period = t % period := by sorry

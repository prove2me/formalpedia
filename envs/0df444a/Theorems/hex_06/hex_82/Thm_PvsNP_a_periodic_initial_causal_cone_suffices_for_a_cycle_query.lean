-- Prove2me | Theorems.hex_06.hex_82.Thm_PvsNP_a_periodic_initial_causal_cone_suffices_for_a_cycle_query
-- name    : PvsNP.a_periodic_initial_causal_cone_suffices_for_a_cycle_query
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:45.377502+00:00
-- url     : https://prove2.me/theorems/0682b025-2bbe-5631-9c7e-c72b989079ff
-- title:
--   A periodic causal cone suffices for an exact finite-cycle query
-- statement:
--   Consider a translation-invariant local evolution on an integer line and the same evolution on a modular cycle. The rules may depend on time. If the initial line agrees with the lifted cycle pattern on the radius-times-time interval around a queried site, the two queried values agree. The rest of the initial line may be arbitrary.
-- source:
--   Finite speed of local dependence and an exact finite spatial quotient.

import Mathlib

theorem PvsNP.a_periodic_initial_causal_cone_suffices_for_a_cycle_query {Slot Symbol : Type} (p : ℕ) (offset : ℕ → Slot → ℤ)
    (rule : ℕ → (Slot → Symbol) → Symbol)
    (line : ℕ → ℤ → Symbol) (cycle : ℕ → ZMod p → Symbol) (radius : ℕ)
    (lineStep : ∀ t a, line (t + 1) a = rule t (fun k => line t (a + offset t k)))
    (cycleStep : ∀ t a, cycle (t + 1) a = rule t (fun k => cycle t (a + (offset t k : ZMod p))))
    (localOffsets : ∀ t k, -(radius : ℤ) ≤ offset t k ∧ offset t k ≤ radius)
    (time : ℕ) (point : ℤ)
    (inside : ∀ a, point - (radius : ℤ) * time ≤ a →
      a ≤ point + (radius : ℤ) * time → line 0 a = cycle 0 (a : ZMod p)) :
    line time point = cycle time (point : ZMod p) := by sorry

-- Prove2me | Theorems.hex_2e.hex_99.Thm_PvsNP_nonlinear_register_update_and_variable_clock_linearize
-- name    : PvsNP.nonlinear_register_update_and_variable_clock_linearize
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:42:43.447729+00:00
-- url     : https://prove2.me/theorems/2e990c37-89dd-55d6-82f1-214b6a157d13
-- title:
--   Six observables give an exact nonlinear register endpoint and clock
-- statement:
--   Increment two natural registers x and y at each round, add their old product to z, and add a fixed offset plus a constant times the old z to elapsed time. The six observables 1, x, y, xy, z, and elapsed time evolve by the displayed fixed rational linear map. Powers of this map therefore give both the exact register values and the exact elapsed time.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

open Function

theorem PvsNP.nonlinear_register_update_and_variable_clock_linearize (offset rate count : ℕ) (c : ℕ × ℕ × ℕ × ℕ) :
    let step := fun (x : ℕ × ℕ × ℕ × ℕ) =>
      (x.1+1, x.2.1+1, x.2.2.1+x.1*x.2.1, x.2.2.2+offset+rate*x.2.2.1)
    let observe := fun (x : ℕ × ℕ × ℕ × ℕ) =>
      (![1, (x.1 : ℚ), (x.2.1 : ℚ), (x.1 : ℚ)*(x.2.1 : ℚ),
        (x.2.2.1 : ℚ), (x.2.2.2 : ℚ)] : Fin 6 → ℚ)
    ∃ linear : Module.End ℚ (Fin 6 → ℚ),
      (∀ v, linear v = ![v 0, v 1 + v 0, v 2 + v 0, v 3 + v 1 + v 2 + v 0,
          v 4 + v 3, v 5 + (offset : ℚ)*v 0 + (rate : ℚ)*v 4]) ∧
      observe ((step^[count]) c) = (linear^count) (observe c) := by sorry

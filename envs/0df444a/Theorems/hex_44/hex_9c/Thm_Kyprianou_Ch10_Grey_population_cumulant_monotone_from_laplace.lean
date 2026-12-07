-- Prove2me | Theorems.hex_44.hex_9c.Thm_Kyprianou_Ch10_Grey_population_cumulant_monotone_from_laplace
-- name    : Kyprianou.Ch10.Grey.population_cumulant_monotone_from_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:19:04.978784+00:00
-- url     : https://prove2.me/theorems/449ceb7c-e391-57c6-9294-85485482cc55
-- title:
--   The identified branching cumulant is monotone in its Laplace parameter
-- statement:
--   The population Laplace kernels decrease in the parameter; compare the closed-form transforms for initial population one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_cumulant_monotone_from_laplace {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass)) :
    ∀ t : Time, Monotone (u t) := by sorry

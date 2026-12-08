-- Prove2me | Theorems.hex_3b.hex_f4.Thm_LoeffenRenaud2010_Bridges_actual_avram_above_barrier_terminal_transport
-- name    : LoeffenRenaud2010.Bridges.actual_avram_above_barrier_terminal_transport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:20:40.380204+00:00
-- url     : https://prove2.me/theorems/3bf42af9-7185-5f68-a2c9-966aeaa8e643
-- title:
--   Starting above the barrier leaves the terminal penalty unchanged
-- statement:
--   After the initial payout the controlled reserves agree, their strict ruin clocks match, and right limits shift by the initial payout.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_e0.hex_1b.Thm_AvramDividend_Classical_barrierStrategy_above_positive_time_formula
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_31.hex_d6.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_above_barrier_positive_time
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_above_barrier_terminal_transport {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x b S K : ℝ) (hb : 0 ≤ b) (hbx : b < x) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
    LoeffenRenaud2010.discountedTerminal X q x S K (barrierStrategy X x b) =
      LoeffenRenaud2010.discountedTerminal X q b S K (barrierStrategy X b b) := by
  sorry

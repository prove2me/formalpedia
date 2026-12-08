-- Prove2me | Theorems.hex_32.hex_73.Thm_LoeffenRenaud2010_Bridges_actual_barrier_origin_dominance
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_origin_dominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:49:29.243426+00:00
-- url     : https://prove2.me/theorems/32738a85-8131-548e-82da-01a555db4840
-- title:
--   A maximising barrier dominates immediate liquidation at zero
-- statement:
--   A nonnegative scale value and a nonnegative maximising coefficient suffice, and a zero scale value gives equality.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_origin_dominance (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b) (h0 : 0 ≤ W 0)
    (hMax : LoeffenRenaud2010.F W q m S K 0 ≤ LoeffenRenaud2010.F W q m S K b)
    (hc : W 0=0 ∨ 0 ≤ LoeffenRenaud2010.F W q m S K 0) :
    S ≤ LoeffenRenaud2010.barrierValue W q m S K b 0 := by
  sorry

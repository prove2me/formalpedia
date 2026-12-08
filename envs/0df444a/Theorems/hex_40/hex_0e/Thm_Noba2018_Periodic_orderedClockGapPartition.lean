-- Prove2me | Theorems.hex_40.hex_0e.Thm_Noba2018_Periodic_orderedClockGapPartition
-- name    : Noba2018.Periodic.orderedClockGapPartition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:40.872939+00:00
-- url     : https://prove2.me/theorems/400ed920-5f38-5555-90c2-40a48a71291c
-- title:
--   Partition deterministic time by successive observations
-- statement:
--   For a locally finite strictly increasing observation sequence, the gap indicators select the first observation strictly after each time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find

open Filter Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.orderedClockGapPartition (T : ℕ → ℝ) (h0 : 0 ≤ T 0) (hT : StrictMono T)
    (htop : Tendsto T atTop atTop) (w : ℕ → ℝ≥0∞) (t : ℝ) :
    (∑' n : ℕ, if (match n with | 0 => 0 | k+1 => T k) ≤ t ∧ t < T n
      then w n else 0) =
      if 0 ≤ t then w (Nat.card {n : ℕ // T n ≤ t}) else 0 := by sorry

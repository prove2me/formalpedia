-- Prove2me | solution 1 for AvramDividend.Classical.rightInterval_upper_strictExit_eq_schedule
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T20:07:17.657004+00:00
-- url     : https://prove2.me/submissions/281e9597-8817-4fb6-ba2c-9811f55c32b8

import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Pairing
import Theorems.hex_ba.hex_b6.Thm_AvramDividend_Classical_rightInterval_upper_before_horizon_grid_iff
import Theorems.hex_92.hex_72.Thm_AvramDividend_Classical_firstPassage_iInf_eq_of_strict_horizon_witness_iff
import Theorems.hex_12.hex_5f.Thm_AvramDividend_Classical_countableSchedule_upper_grid_clock_eq_subtype_inf

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open scoped NNReal ENNReal
open AvramDividend.Classical

/-! The exact right-persistent upper clock uses a single countable schedule. -/
theorem solution
    (g : ℝ≥0 → ℝ) (upper : ℝ)
    (hRight : ∀ s : ℝ≥0, upper < g s →
      ∃ u : ℝ≥0, s < u ∧
        ∀ r : ℝ≥0, s ≤ r → r < u → upper < g r) :
    (⨅ i : {t : ℝ≥0 // upper < g t}, (i.1 : ℝ≥0∞)) =
    (⨅ j : ℕ, if upper <
          g (((Nat.unpair j).2 : ℝ≥0) *
            (((((Nat.unpair j).1 + 1) : ℕ) : ℝ≥0)⁻¹))
        then ((((Nat.unpair j).2 : ℝ≥0) *
          (((((Nat.unpair j).1 + 1) : ℕ) : ℝ≥0)⁻¹)) : ℝ≥0∞)
        else ⊤) := by
  classical
  trans (⨅ j : {p : ℕ × ℕ // 0 < p.1 ∧
      upper < g ((p.2 : ℝ≥0) * (p.1 : ℝ≥0)⁻¹)},
      (((j.1.2 : ℝ≥0) * (j.1.1 : ℝ≥0)⁻¹) : ℝ≥0∞))
  · apply firstPassage_iInf_eq_of_strict_horizon_witness_iff
    intro T
    induction T using ENNReal.recTopCoe with
    | top =>
      constructor
      · rintro ⟨⟨t, ht⟩, -⟩
        obtain ⟨n, hn, k, -, hX⟩ :=
          (rightInterval_upper_before_horizon_grid_iff
            g upper hRight (t + 1)).1 ⟨t, lt_add_one t, ht⟩
        exact ⟨⟨(n, k), hn, hX⟩, ENNReal.coe_lt_top⟩
      · rintro ⟨⟨p, hp, hX⟩, -⟩
        exact ⟨⟨_, hX⟩, ENNReal.coe_lt_top⟩
    | coe T =>
      have h := rightInterval_upper_before_horizon_grid_iff
        g upper hRight T
      constructor
      · rintro ⟨⟨t, ht⟩, htT⟩
        obtain ⟨n, hn, k, hk, hX⟩ :=
          h.1 ⟨t, ENNReal.coe_lt_coe.1 htT, ht⟩
        exact ⟨⟨(n, k), hn, hX⟩, ENNReal.coe_lt_coe.2 hk⟩
      · rintro ⟨⟨p, hp, hX⟩, hpT⟩
        exact ⟨⟨_, hX⟩, hpT⟩
  · exact (countableSchedule_upper_grid_clock_eq_subtype_inf g upper).symm

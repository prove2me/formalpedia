-- Prove2me | solution 1 for N4Code.linPsi_pos_of_succ_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:35.934699+00:00
-- url     : https://prove2.me/submissions/27c538ec-3d35-444d-947d-e2f5586811e8

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_e3.hex_f1.Thm_N4Code_linPsi_eq_sum_diff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (i0 : ℕ) (hi0 : i0 < d)
    (hgt : linAlpha3 C t (i0 + 1) > linAlpha5 C t i0)
    (h : ∀ i : ℕ, i < d → linAlpha3 C t (i + 1) ≥ linAlpha5 C t i) :
    0 < linPsi C t d := by
  rw [linPsi_eq_sum_diff C t d hd]
  have hnonneg : ∀ i ∈ Finset.Icc 0 (d - 1),
      0 ≤ (linAlpha3 C t (i + 1) : ℤ) - (linAlpha5 C t i : ℤ) := by
    intro i hi
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hle' : i + 1 ≤ d - 1 + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hi).2
    have hid : i < d := by
      have hle : i + 1 ≤ d := by rwa [hsub] at hle'
      exact Nat.lt_of_succ_le hle
    exact sub_nonneg.mpr (by exact_mod_cast h i hid)
  have hmem : i0 ∈ Finset.Icc 0 (d - 1) := by
    simp [Finset.mem_Icc]
    exact Nat.le_pred_of_lt hi0
  have hle := Finset.single_le_sum hnonneg hmem
  have hpos : 0 < (linAlpha3 C t (i0 + 1) : ℤ) - (linAlpha5 C t i0 : ℤ) :=
    sub_pos.mpr (by exact_mod_cast hgt)
  exact lt_of_lt_of_le hpos hle
end N4Code

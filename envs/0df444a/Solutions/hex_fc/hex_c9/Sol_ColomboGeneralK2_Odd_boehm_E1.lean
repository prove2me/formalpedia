-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:31.431653+00:00
-- url     : https://prove2.me/submissions/1cd40fc5-2dda-4a57-8535-fe5eaa519a3f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_73.hex_db.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_ge_tau
import Theorems.hex_a6.hex_78.Thm_ColomboGeneralK2_Odd_aCoeff_of_lt
import Theorems.hex_57.hex_e8.Thm_ColomboGeneralK2_Odd_aCoeff_of_ge
import Theorems.hex_bb.hex_0c.Thm_ColomboGeneralK2_Odd_aCoeff_of_band
import Theorems.hex_5e.hex_23.Thm_ColomboGeneralK2_Odd_wLK_insertKnot_id
import Theorems.hex_14.hex_ef.Thm_ColomboGeneralK2_Odd_wLK_eq_ratio
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (x : ℝ) (hbound : i + k + 2 ≤ n) :
    wLK K i k x * aCoeff K τ i k =
      aCoeff K τ i (k + 1) * wLK (insertKnot K τ) i k x := by
  by_cases h_id : i + k + 2 < insertPos K τ
  · have ha : aCoeff K τ i k = 1 := aCoeff_of_lt K τ i k (by omega)
    have ha1 : aCoeff K τ i (k + 1) = 1 := aCoeff_of_lt K τ i (k + 1) h_id
    rw [ha, ha1, mul_one, one_mul]
    exact wLK_insertKnot_id K τ x (by omega)
  · by_cases h_sh : insertPos K τ ≤ i
    · have ha : aCoeff K τ i k = 0 := aCoeff_of_ge K τ i k h_sh
      have ha1 : aCoeff K τ i (k + 1) = 0 := aCoeff_of_ge K τ i (k + 1) h_sh
      rw [ha, ha1, mul_zero, zero_mul]
    · have hlt : i < insertPos K τ := by omega
      by_cases h_ak : i + k + 1 < insertPos K τ
      · have ha : aCoeff K τ i k = 1 := aCoeff_of_lt K τ i k h_ak
        have hidx : i + k + 2 = insertPos K τ := by omega
        have ha1 : aCoeff K τ i (k + 1) = 1 := by
          have hnot : ¬ i + k + 2 < insertPos K τ := by omega
          rw [aCoeff_of_band K τ i (k + 1) hnot hlt]
          rw [show i + (k + 1) + 1 = insertPos K τ by omega, knotAt_insertKnot_eq]
          have hin : i < n := by omega
          have hKi_lt : knotAt K i < τ := by
            rw [knotAt_lt K i hin]
            exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
          exact div_self (sub_ne_zero.mpr (ne_of_gt hKi_lt))
        rw [ha, ha1, mul_one, one_mul]
        exact wLK_insertKnot_id K τ x h_ak
      · have hnot1 : ¬ i + k + 1 < insertPos K τ := by omega
        have hnot2 : ¬ i + k + 2 < insertPos K τ := by omega
        rw [wLK_eq_ratio K i k x, wLK_eq_ratio (insertKnot K τ) i k x,
          aCoeff_of_band K τ i k hnot1 hlt, aCoeff_of_band K τ i (k + 1) hnot2 hlt]
        rw [knotAt_insertKnot_lt K τ hlt]
        rw [show i + (k + 1) + 1 = i + k + 2 by omega]
        have hg : insertPos K τ < i + k + 2 := by omega
        have hgt := knotAt_insertKnot_gt K τ hg (by omega)
        have hidx2 : (i + k + 2) - 1 = i + k + 1 := by omega
        rw [hidx2] at hgt
        rw [hgt]
        have hin : i < n := by omega
        have hKi_lt : knotAt K i < τ := by
          rw [knotAt_lt K i hin]
          exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
        have hik1n : i + k + 1 < n := by omega
        have htau_le_K : τ ≤ knotAt K (i + k + 1) := by
          rw [knotAt_lt K (i + k + 1) hik1n]
          exact insertPos_ge_of_le hK τ (i := ⟨i + k + 1, hik1n⟩) (le_of_not_gt hnot1)
        have hden1 : knotAt K (i + k + 1) - knotAt K i ≠ 0 :=
          ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi_lt htau_le_K))
        have hden2 : knotAt (insertKnot K τ) (i + k + 1) - knotAt K i ≠ 0 :=
          ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi_lt
            (knotAt_insertKnot_ge_tau hK τ (le_of_not_gt hnot1) (by omega))))
        field_simp [hden1, hden2]
end ColomboGeneralK2.Odd

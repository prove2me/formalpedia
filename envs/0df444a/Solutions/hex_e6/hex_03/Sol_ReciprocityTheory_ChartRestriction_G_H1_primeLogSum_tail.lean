-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:25:20.17154+00:00
-- url     : https://prove2.me/submissions/6e9f2951-aa33-4f30-b4ce-ac225ed986c6

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Theorems.hex_17.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_log_le
import Theorems.hex_b4.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_H1_sum_Icc_log_div_le_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 31 N, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (5 * Real.log 2 + 1) / 29 := by
  by_cases hN : N ≤ 30
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]) (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, N = 30 + k := ⟨N - 30, by omega⟩
    have h1 := sum_Icc_log_div_le_sub k
    have h2 : 0 ≤ (Real.log ((30 + k : ℕ) : ℝ) + 1) / (((30 + k : ℕ) : ℝ) - 1) := by
      have h30 : (30:ℝ) ≤ ((30 + k : ℕ) : ℝ) := by
        push_cast
        linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      apply div_nonneg
      · linarith [Real.log_nonneg (show (1:ℝ) ≤ ((30 + k : ℕ) : ℝ) by linarith)]
      · linarith
    have h3 : Real.log ((30 : ℕ) : ℝ) ≤ 5 * Real.log 2 := by
      have := primeLogSum_log_le 30 5 (by norm_num) (by norm_num)
      exact_mod_cast this
    have h4 : (Real.log ((30 : ℕ) : ℝ) + 1) / (((30 : ℕ) : ℝ) - 1) ≤ (5 * Real.log 2 + 1) / 29 := by
      have e : (((30 : ℕ) : ℝ) - 1) = 29 := by norm_num
      have h5 : Real.log ((30 : ℕ) : ℝ) + 1 ≤ 5 * Real.log 2 + 1 := add_le_add h3 le_rfl
      rw [e]
      first
      | exact div_le_div_of_nonneg_right h5 (by norm_num)
      | exact (div_le_div_iff_of_pos_right (by norm_num)).mpr h5
      | exact (div_le_div_right (by norm_num)).mpr h5
      | gcongr
    exact le_trans h1 (le_trans (sub_le_self _ h2) h4)
end ReciprocityTheory.ChartRestriction.G.H1

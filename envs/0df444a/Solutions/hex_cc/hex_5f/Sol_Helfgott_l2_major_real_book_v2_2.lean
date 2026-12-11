-- Prove2me | solution 2 for Helfgott.l2_major_real_book_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T02:31:06.643944+00:00
-- url     : https://prove2.me/submissions/a5aae747-d2a9-4e2d-9e4d-9f169953a881
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Theorems.hex_61.hex_db.Thm_Helfgott_Jq_bounds_book_v4
import Theorems.hex_a5.hex_1f.Thm_Helfgott_sum_Qset_mPhi_bounds_book_v4
import Theorems.hex_18.hex_c9.Thm_Helfgott_sum_arcs_le_integral_majorArcs_book_v5
open MeasureTheory Set
open scoped BigOperators Classical

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x) :
    (8.6296 : ℝ) * x ≤
      ∫ α in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
        ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2 := by
  have hx0 : 0 < x := by positivity
  -- 1. 反向覆盖：Σ_q Σ_b ∫arc ≤ ∫_𝔐
  have hcover := Helfgott.sum_arcs_le_integral_majorArcs_book_v5 (x := x) hx
  -- 2. |Qset 150000| ≤ 300000
  have hfloor : Nat.floor (2 * (150000 : ℝ)) = 300000 := by norm_num
  have hcard : ((Helfgott.Qset (150000 : ℝ)).card : ℝ) ≤ 300000 := by
    have hsub : Helfgott.Qset (150000 : ℝ) ⊆ Finset.Icc (1 : ℕ) 300000 := by
      intro q hq
      have h1 : q ∈ Finset.Icc (1 : ℕ) (Nat.floor (2 * (150000 : ℝ))) := (Finset.mem_filter.1 hq).1
      rw [hfloor] at h1
      exact h1
    have h2 : (Helfgott.Qset (150000 : ℝ)).card ≤ (Finset.Icc (1 : ℕ) 300000).card :=
      Finset.card_le_card hsub
    have h3 : (Finset.Icc (1 : ℕ) 300000).card = 300000 := by simp
    rw [h3] at h2
    exact_mod_cast h2
  -- 3. 逐模数下界求和
  have hsum_lb :
      ∑ q ∈ Helfgott.Qset (150000 : ℝ),
          (0.63907 * Helfgott.mPhi q * x - 9.62e-4 * Helfgott.mPhi q * x - 3.6e-9 * x) ≤
        ∑ q ∈ Helfgott.Qset (150000 : ℝ), ∑ b ∈ Helfgott.Bset q,
          ∫ y in Helfgott.arc 8 150000 x q b,
            ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 :=
    Finset.sum_le_sum fun q hq => (Helfgott.Jq_bounds_book_v4 (x := x) hx hq).1
  -- 4. 求和代数化简
  have halg :
      ∑ q ∈ Helfgott.Qset (150000 : ℝ),
          (0.63907 * Helfgott.mPhi q * x - 9.62e-4 * Helfgott.mPhi q * x - 3.6e-9 * x)
        = (0.63907 - 9.62e-4) * x * (∑ q ∈ Helfgott.Qset (150000 : ℝ), Helfgott.mPhi q)
            - 3.6e-9 * x * ((Helfgott.Qset (150000 : ℝ)).card : ℝ) := by
    have hterm : ∀ q, 0.63907 * Helfgott.mPhi q * x - 9.62e-4 * Helfgott.mPhi q * x - 3.6e-9 * x
        = ((0.63907 - 9.62e-4) * x) * Helfgott.mPhi q - 3.6e-9 * x := fun q => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  -- 5. 数值与单调性
  obtain ⟨hm1, hm2⟩ := Helfgott.sum_Qset_mPhi_bounds_book_v4
  have hnum : (8.6296 : ℝ) ≤ (0.63907 - 9.62e-4) * 13.597558 - 3.6e-9 * 300000 := by norm_num
  have hA : (0.63907 - 9.62e-4) * 13.597558 * x
      ≤ (0.63907 - 9.62e-4) * (∑ q ∈ Helfgott.Qset (150000 : ℝ), Helfgott.mPhi q) * x := by
    have h2 : (0.63907 - 9.62e-4 : ℝ) * 13.597558
        ≤ (0.63907 - 9.62e-4) * (∑ q ∈ Helfgott.Qset (150000 : ℝ), Helfgott.mPhi q) :=
      mul_le_mul_of_nonneg_left hm1 (by norm_num)
    nlinarith [h2, hx0]
  have hB : 3.6e-9 * x * ((Helfgott.Qset (150000 : ℝ)).card : ℝ) ≤ 3.6e-9 * x * 300000 := by
    have h2 := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 3.6e-9 * x)
    linarith
  have hstep : (8.6296 : ℝ) * x
      ≤ (0.63907 - 9.62e-4) * x * (∑ q ∈ Helfgott.Qset (150000 : ℝ), Helfgott.mPhi q)
          - 3.6e-9 * x * ((Helfgott.Qset (150000 : ℝ)).card : ℝ) := by
    nlinarith [hA, hB, mul_le_mul_of_nonneg_right hnum (le_of_lt hx0)]
  have hstep' : (8.6296 : ℝ) * x
      ≤ ∑ q ∈ Helfgott.Qset (150000 : ℝ),
          (0.63907 * Helfgott.mPhi q * x - 9.62e-4 * Helfgott.mPhi q * x - 3.6e-9 * x) := by
    rw [halg]
    exact hstep
  linarith [hstep', hsum_lb, hcover]
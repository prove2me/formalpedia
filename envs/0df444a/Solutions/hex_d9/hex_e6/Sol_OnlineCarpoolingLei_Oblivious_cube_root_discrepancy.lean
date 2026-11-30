-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.cube_root_discrepancy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:59.911262+00:00
-- url     : https://prove2.me/submissions/ff7c45d9-7e3d-460c-8aa9-5c864bd5fc70

import Mathlib
import Definitions.hex_4a.hex_bf.Def_OnlineCarpoolingLei_Oblivious_Model
import Theorems.hex_f1.hex_2f.Thm_OnlineCarpoolingLei_Oblivious_paperAlg_measurable
import Theorems.hex_b6.hex_06.Thm_OnlineCarpoolingLei_Oblivious_paperAlg_tail
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : OnlineAlgorithm n, A.IsMeasurable ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℕ → Ω → ℝ), IsUniformTape P U →
        ∀ (E : ℕ → Edge n) (T : ℕ), 1 ≤ T →
          (∀ D : ℕ, 300 ≤ D →
            P {ω | D ≤ maxDisc (A.disc E fun t => U t ω) T} ≤
              ENNReal.ofReal (12 * T * Real.exp (-((D : ℝ) / 40) ^ 3))) ∧
          (∀ c : ℝ, 0 ≤ c →
            ENNReal.ofReal (1 - Real.exp (-c)) ≤
              P {ω | ((maxDisc (A.disc E fun t => U t ω) T : ℕ) : ℝ) <
                max 300 (40 * (c + Real.log (12 * T)) ^ ((1 : ℝ) / 3))}) := by
  refine ⟨paperAlg n, paperAlg_measurable n, ?_⟩
  intro Ω _ P _ U hU E T hT
  have htail := fun D hD => paperAlg_tail n hn P U hU E T hT D hD
  refine ⟨htail, ?_⟩
  intro c hc
  set M : Ω → ℕ := fun ω => maxDisc ((paperAlg n).disc E fun t => U t ω) T with hM
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log (12 * T) := Real.log_nonneg (by linarith)
  set x : ℝ := c + Real.log (12 * T) with hx
  have hx0 : 0 ≤ x := by linarith
  set r : ℝ := 40 * x ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 ≤ r := by positivity
  set D : ℕ := max 300 ⌈r⌉₊ with hD
  have hD300 : 300 ≤ D := le_max_left _ _
  have hDr : r ≤ (D : ℝ) := by
    calc r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      _ ≤ (D : ℝ) := by exact_mod_cast le_max_right _ _
  have hcube : x ≤ ((D : ℝ) / 40) ^ 3 := by
    have h1 : x ^ ((1 : ℝ) / 3) ≤ (D : ℝ) / 40 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    calc x = (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := h2.symm
      _ ≤ ((D : ℝ) / 40) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity) h1
  have hP : P {ω | D ≤ M ω} ≤ ENNReal.ofReal (Real.exp (-c)) := by
    refine (htail D hD300).trans (ENNReal.ofReal_le_ofReal ?_)
    have h12 : (0 : ℝ) < 12 * T := by linarith
    calc 12 * (T : ℝ) * Real.exp (-((D : ℝ) / 40) ^ 3)
        ≤ 12 * T * Real.exp (-x) := by
          apply mul_le_mul_of_nonneg_left _ h12.le
          apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp (-c) := by
          rw [hx, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log h12]
          field_simp
  have hsub : {ω | M ω < D} ⊆ {ω | ((M ω : ℕ) : ℝ) < max 300 r} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rcases le_total ⌈r⌉₊ 300 with h | h
    · have : D = 300 := max_eq_left h
      have : M ω ≤ 299 := by omega
      have : ((M ω : ℕ) : ℝ) ≤ 299 := by exact_mod_cast this
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · have hDc : D = ⌈r⌉₊ := max_eq_right h
      have hlt : M ω + 1 ≤ ⌈r⌉₊ := by omega
      have hc1 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
      have : ((M ω : ℕ) : ℝ) + 1 ≤ (⌈r⌉₊ : ℝ) := by exact_mod_cast hlt
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hunion : (1 : ENNReal) ≤ P {ω | D ≤ M ω} + P {ω | ((M ω : ℕ) : ℝ) < max 300 r} := by
    calc (1 : ENNReal) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | D ≤ M ω} ∪ {ω | ((M ω : ℕ) : ℝ) < max 300 r}) := by
          apply measure_mono
          intro ω _
          by_cases h : D ≤ M ω
          · exact Or.inl h
          · exact Or.inr (hsub (by simpa using h))
      _ ≤ _ := measure_union_le _ _
  have hfin : ENNReal.ofReal (1 - Real.exp (-c)) ≤ 1 - P {ω | D ≤ M ω} := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hP _
  calc ENNReal.ofReal (1 - Real.exp (-c)) ≤ 1 - P {ω | D ≤ M ω} := hfin
    _ ≤ P {ω | ((M ω : ℕ) : ℝ) < max 300 r} := by
        rw [tsub_le_iff_left]; exact hunion

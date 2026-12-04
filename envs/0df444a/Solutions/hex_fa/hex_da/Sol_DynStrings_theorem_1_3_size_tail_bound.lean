-- Prove2me | solution 1 for DynStrings.theorem_1_3_size_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:12:32.319689+00:00
-- url     : https://prove2.me/submissions/bc923340-3e02-401c-b42f-89b86d381f08

import Theorems.hex_a9.hex_63.Thm_DynStrings_theorem_5_1_relative_grammar_size
import Theorems.hex_75.hex_01.Thm_DynStrings_lemma_5_11_dyadic_sum

open MeasureTheory ProbabilityTheory DynStrings

private theorem one_le_lg (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem sigma_le_delta {α : Type} [DecidableEq α] (S : List α) :
    (sigma S : ℝ) ≤ delta S := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 S.length))
    (fun m => (dsub m S : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  simpa [sigma, delta, maxRatio] using h

private theorem deltaRel_zero {α : Type} [DecidableEq α] (S : List α) :
    deltaRel S 0 = delta S := by
  simp [deltaRel, delta, enov, subsColl, dsub]

private theorem lam_pos {α : Type} [DecidableEq α] (S : List α) :
    0 < Lam S 0 := by
  unfold Lam
  apply Finset.sum_pos'
  · intro p _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem size_le_relative {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (S : List α) :
    size lt S ≤ Grel lt S 0 := by
  classical
  unfold size Grel
  have hexcl : excl lt S 0 = grammar lt S := by simp [excl]
  rw [hexcl]
  exact Finset.sum_le_sum fun A _ => by cases A <;> simp [StrSym.weight, StrSym.deg]

theorem solution :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (α : Type) [DecidableEq α] (S : List α) (Ω : Type) [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ord : ℕ → Ω → StrSym α → StrSym α → Prop),
        IsRandomOrders μ ord → 2 ≤ sigma S →
        (∀ T : ℝ, c₁ * Dspace S ≤ T →
          μ {ω | T < (size (fun k => ord k ω) S : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-(c₂ * (T / delta S) * Real.logb 2 (T / Dspace S))))) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          μ {ω | C * (Dspace S + delta S * lg (1 / ε)) < (size (fun k => ord k ω) S : ℝ)} ≤
            ENNReal.ofReal ε) := by
  obtain ⟨C, c, C', hC, hc, hC', hrelative⟩ := theorem_5_1_relative_grammar_size
  obtain ⟨C₀, hC₀, hdyadic⟩ := lemma_5_11_dyadic_sum
  let B := max 1 C₀
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : C₀ ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  refine ⟨max (C * B) (B ^ 2), c / 4, C' * max B 2, ?_, by positivity,
    by positivity, ?_⟩
  · exact (mul_pos hC hBpos).trans_le (le_max_left _ _)
  intro α _ S Ω _ μ _ ord hord hσ
  have hlength : 2 ≤ S.length := by
    have hcard : sigma S ≤ S.length := by
      simpa [sigma, dsub, subs] using
        (List.toFinset_card_le ((List.range (S.length + 1 - 1)).map
          fun i => frag S i (i + 1)))
    exact hσ.trans hcard
  have hne : S ≠ [] := by
    rintro rfl
    simp at hlength
  have hδ : 2 ≤ delta S := by
    have hsigma : (2 : ℝ) ≤ (sigma S : ℝ) := by exact_mod_cast hσ
    exact hsigma.trans (sigma_le_delta S)
  have hδpos : 0 < delta S := by linarith
  have hγ : 1 + delta S ≤ 2 * delta S := by linarith
  have hD : 0 < Dspace S :=
    mul_pos hδpos (zero_lt_one.trans_le (one_le_lg _))
  have hΛpos : 0 < Lam S 0 := lam_pos S
  have hΛ : Lam S 0 ≤ B * Dspace S :=
    (hdyadic α S hlength hσ).2.trans
      (mul_le_mul_of_nonneg_right hB₀ hD.le)
  have hsize (ω : Ω) : (size (fun k => ord k ω) S : ℝ) ≤
      (Grel (fun k => ord k ω) S 0 : ℝ) := by
    exact_mod_cast size_le_relative (fun k => ord k ω) S
  obtain ⟨htail, hprob⟩ := hrelative α S 0 Ω μ ord hne hord
  rw [deltaRel_zero] at htail hprob
  constructor
  · intro T hT
    have hTrelative : C * Lam S 0 ≤ T := calc
      C * Lam S 0 ≤ C * (B * Dspace S) := mul_le_mul_of_nonneg_left hΛ hC.le
      _ = (C * B) * Dspace S := (mul_assoc _ _ _).symm
      _ ≤ T := (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le).trans hT
    have hTsq : B ^ 2 * Dspace S ≤ T :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le).trans hT
    have hTpos : 0 < T := (mul_pos (pow_pos hBpos _) hD).trans_le hTsq
    have hlog_base : (1 : ℝ) < 2 := by norm_num
    have hlogB : Real.logb 2 (Lam S 0 / Dspace S) ≤ Real.logb 2 B :=
      Real.logb_le_logb_of_le hlog_base (div_pos hΛpos hD)
        ((div_le_iff₀ hD).2 hΛ)
    have hlogT : 2 * Real.logb 2 B ≤ Real.logb 2 (T / Dspace S) := by
      simpa [Real.logb_pow] using
        (Real.logb_le_logb_of_le hlog_base (pow_pos hBpos 2)
          ((le_div_iff₀ hD).2 hTsq))
    have hlog : Real.logb 2 (T / Dspace S) / 2 ≤ Real.logb 2 (T / Lam S 0) := by
      rw [Real.logb_div hTpos.ne' hD.ne'] at hlogT ⊢
      rw [Real.logb_div hΛpos.ne' hD.ne'] at hlogB
      rw [Real.logb_div hTpos.ne' hΛpos.ne']
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 (T / Dspace S) :=
      (mul_nonneg (by norm_num) (Real.logb_nonneg hlog_base hB)).trans hlogT
    have hratio : T / (2 * delta S) ≤ T / (1 + delta S) :=
      div_le_div_of_nonneg_left hTpos.le (by positivity) hγ
    have hexponent : (c / 4) * (T / delta S) * Real.logb 2 (T / Dspace S) ≤
        c * (T / (1 + delta S)) * Real.logb 2 (T / Lam S 0) := calc
      _ = c * ((T / (2 * delta S)) * (Real.logb 2 (T / Dspace S) / 2)) := by ring
      _ ≤ c * ((T / (1 + delta S)) * Real.logb 2 (T / Lam S 0)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hratio hlog (by positivity) (by positivity)) hc.le
      _ = _ := (mul_assoc _ _ _).symm
    exact (measure_mono (fun ω hω => lt_of_lt_of_le hω (hsize ω))).trans
      ((htail T hTrelative).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hexponent))))
  · intro ε hε hε₁
    let s := Real.logb 2 (1 / ε)
    have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) (by
      apply (le_div_iff₀ hε).2
      simpa using hε₁.le)
    have hs_lg : s ≤ lg (1 / ε) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (le_max_right _ _)
    have hthreshold :
        C' * (Lam S 0 + (1 + delta S) * s / lg ((1 + delta S) * s / Lam S 0)) ≤
          C' * max B 2 * (Dspace S + delta S * lg (1 / ε)) := calc
      _ ≤ C' * (Lam S 0 + (1 + delta S) * s) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (div_le_self (by positivity) (one_le_lg _))) hC'.le
      _ ≤ C' * (B * Dspace S + 2 * delta S * lg (1 / ε)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add hΛ (mul_le_mul hγ hs_lg hs (by positivity))) hC'.le
      _ ≤ C' * (max B 2 * Dspace S + max B 2 * (delta S * lg (1 / ε))) := by
        rw [mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hδpos.le (zero_lt_one.trans_le (one_le_lg _)).le))) hC'.le
      _ = _ := by rw [← mul_add, ← mul_assoc]
    exact (measure_mono (fun ω hω =>
      lt_of_le_of_lt hthreshold (lt_of_lt_of_le hω (hsize ω)))).trans (hprob ε hε hε₁)

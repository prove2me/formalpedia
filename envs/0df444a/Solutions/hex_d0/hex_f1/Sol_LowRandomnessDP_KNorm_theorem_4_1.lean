-- Prove2me | solution 1 for LowRandomnessDP.KNorm.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:43:57.30169+00:00
-- url     : https://prove2.me/submissions/6f981bca-71db-4239-ad12-08715527e2ca

import Theorems.hex_35.hex_7a.Thm_LowRandomnessDP_KNorm_theorem_3_2
import Theorems.hex_ed.hex_6a.Thm_LowRandomnessDP_KNorm_lemma_4_3
import Theorems.hex_5f.hex_9e.Thm_LowRandomnessDP_KNorm_lemma_4_4
import Theorems.hex_66.hex_44.Thm_LowRandomnessDP_KNorm_lemma_4_5

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

theorem LowRandomnessDP.KNorm.MainAux.pmf_map_tsum {α β : Type} (q : PMF α) (g : α → β)
    (h : β → ℝ≥0∞) : ∑' b, (q.map g) b * h b = ∑' a, q a * h (g a) := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1
  funext a
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [hb]

theorem solution :
    ∃ Ce Cb : ℝ, 0 < Ce ∧ 0 < Cb ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Vec d), IsBody K →
      ∀ ε : ℝ, 0 < ε → ∀ (D : Type) (adj : D → D → Prop), Std.Symm adj →
      ∀ f : D → Vec d, SensitivityOne adj K f →
        ∃ T : D → DDG (Vec d),
          PureDP adj ε (fun x => (T x).law.toMeasure) ∧
          (∀ x, expectedError K (T x) (f x) ≤ ENNReal.ofReal (Ce * d / ε)) ∧
          randomnessComplexity T ≤ ENNReal.ofReal (Cb * Real.logb 2 d) := by
  obtain ⟨C, hC, h32⟩ := theorem_3_2
  set B : ℝ := max C 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  obtain ⟨S₀a, hS₀a, h44⟩ := lemma_4_4 B hB1
  obtain ⟨S₀b, hS₀b, h45⟩ := lemma_4_5 B hB1
  set S : ℝ := max S₀a S₀b with hS
  have hSpos : 0 < S := lt_of_lt_of_le hS₀a (le_max_left _ _)
  obtain ⟨Cdist, Ce, _, hCe, h44'⟩ := h44 S (le_max_left _ _)
  obtain ⟨Ch, Cb, _, hCb, h45'⟩ := h45 S (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Ce, Cb * Real.log 2, hCe, mul_pos hCb hlog2, ?_⟩
  intro d hd K hK ε hε D adj hadj f hf
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hρ : 0 < S * d / ε := div_pos (mul_pos hSpos hdpos) hε
  obtain ⟨P, k, hP, hrate, -⟩ := h32 d (by omega) K hK (S * d / ε) hρ
  have hrateB : RateBound B d k := by
    intro ℓ h1 h2
    refine le_trans (hrate ℓ h1 h2) ?_
    have : 0 ≤ (d : ℝ) * Real.log (d + 1) * Real.exp ((d : ℝ) / ℓ) := by
      have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    have := mul_le_mul_of_nonneg_right (le_max_left C 1) this
    simpa [mul_assoc] using this
  obtain ⟨p, T, hp, -, hlaw, hmeas, hrc⟩ := h45' d hd K hK ε hε P k hP hrateB D f
  obtain ⟨-, -, -, hDP⟩ := lemma_4_3 K hK P k (S * d / ε) hP ε hε adj hadj f hf
  let T' : D → DDG (Vec d) := fun x =>
    { leaves := (T x).leaves
      label := fun w => P.representative ((T x).label w)
      prefix_free := (T x).prefix_free
      terminates := (T x).terminates }
  have hT'law : ∀ x, (T' x).law = (T x).law.map P.representative := by
    intro x
    simp only [DDG.law, PMF.map_comp]
    rfl
  refine ⟨T', ?_, ?_, ?_⟩
  · intro x y hxy E hE
    show (T' x).law.toMeasure E ≤ ENNReal.ofReal (Real.exp ε) * (T' y).law.toMeasure E
    rw [hT'law x, hT'law y, hmeas x, hmeas y]
    exact hDP x y hxy E hE
  · intro x
    obtain ⟨-, p', hp', -, herr⟩ := h44' d hd K hK ε hε P k hP hrateB (f x)
    have hpp : p' = p x := by
      ext c
      rw [hp', hp]
    subst hpp
    unfold expectedError
    rw [hT'law x, hlaw x, MainAux.pmf_map_tsum]
    exact herr
  · have hrc' : randomnessComplexity T' = randomnessComplexity T := rfl
    rw [hrc']
    refine le_trans hrc (le_of_eq ?_)
    congr 1
    rw [Real.logb]
    field_simp

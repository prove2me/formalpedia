-- Prove2me | solution 1 for ProphetLDP.Xq_private_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:42.60449+00:00
-- url     : https://prove2.me/submissions/f18befac-2e8d-45d0-b18d-e2f23ed1b315

import Theorems.hex_38.hex_2f.Thm_ProphetLDP_theorem_4_4
import Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private lemma validXq (ε : ℝ) (n : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    InClass (Xq ε n q) := by
  intro i
  unfold Xq
  split
  · exact ⟨inferInstance, by simp⟩
  · constructor
    · constructor
      simp [twoPoint, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
    · simp [twoPoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        ENNReal.mul_ne_top]

private lemma earlyStep (ε q : ℝ) (hε : 0 ≤ ε) (h0 : 0 < q) (h1 : q < 1) :
    let v := Real.toNNReal (1 + Real.exp (-ε) * (1-q)/q)
    max (max (mean (twoPoint q v)) 1) (∫⁻ x, phi ε x 1 ∂twoPoint q v) = 1 := by
  let a := 1 + Real.exp (-ε) * (1-q)/q
  have ha : 1 ≤ a := by dsimp [a]; exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1.le)) h0.le)
  have he := Real.exp_pos ε
  have he1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hq1 : 0 ≤ 1-q := by linarith
  have hva : (1 : ℝ≥0∞) ≤ (Real.toNNReal a : ℝ≥0∞) := by
    simpa [ENNReal.ofReal] using ENNReal.ofReal_le_ofReal ha
  change max (max (mean (twoPoint q a.toNNReal)) 1) (∫⁻ x, phi ε x 1 ∂twoPoint q a.toNNReal) = 1
  simp only [mean,twoPoint,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
    ENNReal.coe_zero,mul_zero,add_zero,phi,max_eq_left hva,min_eq_right hva,max_eq_right (show (0:ℝ≥0∞) ≤ 1 by norm_num),
    min_eq_left (show (0:ℝ≥0∞) ≤ 1 by norm_num),mul_one]
  have hmean : q*a ≤ 1 := by
    dsimp [a]
    field_simp
    nlinarith [mul_nonneg hq1 (sub_nonneg.mpr he1)]
  have hpay : q*(Real.exp ε/(1+Real.exp ε)*a+1/(1+Real.exp ε))+
      (1-q)*(Real.exp ε/(1+Real.exp ε)) = 1 := by
    dsimp [a]
    rw [Real.exp_neg]
    field_simp
    ring
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hμ := ENNReal.ofReal_le_ofReal hmean
  simp only [ENNReal.ofReal_mul h0.le, ENNReal.ofReal_one] at hμ
  have hh := congrArg ENNReal.ofReal hpay
  have hp : 0 ≤ Real.exp ε/(1+Real.exp ε) := by positivity
  have ht : 0 ≤ 1/(1+Real.exp ε) := by positivity
  rw [ENNReal.ofReal_add (mul_nonneg h0.le (add_nonneg (mul_nonneg hp ha0) ht)) (mul_nonneg hq1 hp),
    ENNReal.ofReal_mul h0.le, ENNReal.ofReal_add (mul_nonneg hp ha0) ht, ENNReal.ofReal_mul hp,
    ENNReal.ofReal_mul hq1, ENNReal.ofReal_one] at hh
  change max (max (ENNReal.ofReal q * ENNReal.ofReal a) 1) _ = 1
  rw [max_eq_right hμ]
  apply max_eq_left
  convert! hh.le using 1

private lemma recXq (ε q : ℝ) (hε : 0 ≤ ε) (h0 : 0 < q) (h1 : q < 1)
    (n j : ℕ) (hj : j < n) : Wseq ε (Xq ε n q) j = 1 := by
  rw [Wseq, dif_pos hj]
  by_cases hl : j+1 = n
  · have ht : Wseq ε (Xq ε n q) (j+1) = 0 := by rw [Wseq, dif_neg (by omega)]
    have hcoef : ENNReal.ofReal (Real.exp ε/(1+Real.exp ε)) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by positivity : 0 < 1+Real.exp ε)).mpr (by linarith : Real.exp ε ≤ 1+Real.exp ε))
    rw [ht]
    simp [Xq, hl, mean, phi, max_eq_left hcoef]
  · rw [recXq ε q hε h0 h1 n (j+1) (by omega)]
    simpa [Xq,hl] using earlyStep ε q hε h0 h1
termination_by n-j

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq : q ∈ Set.Ioo 0 1) :
    W ε (Xq ε n q) = 1 := by
  rw [(theorem_4_4 ε hε _ (validXq ε n hq.1.le hq.2.le)).2.2.2]
  exact recXq ε q hε hq.1 hq.2 n 0 (by omega)

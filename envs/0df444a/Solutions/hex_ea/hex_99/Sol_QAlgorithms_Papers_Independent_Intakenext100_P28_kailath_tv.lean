-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P28.kailath_tv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:03:43.157685+00:00
-- url     : https://prove2.me/submissions/6d369287-4313-4731-b3e6-9ae4367c7141

import Definitions.hex_a2.hex_65.Def_QAlgorithms_Papers_Independent_Intakenext100_P28
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set Filter

open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P28

universe u

attribute [local instance] Classical.propDecidable

/-- Theorem 19: TV^2/4<=1-exp(-D_(1/2)(P||Q)). Sason--Verdu, arXiv:1508.00335v7, PDF p.38.  -/
theorem _root_.solution
    {A : Type u} [MeasurableSpace A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fullVariation P Q ^ 2 / 4 ≤ 1 -
      (∫⁻ x, ENNReal.ofReal (Real.sqrt (rnDensityReal P (P + Q) x * rnDensityReal Q (P + Q) x)) ∂(P + Q)) ^ 2  := by
  set μ := P + Q with hμ
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.add_right (Measure.AbsolutelyContinuous.refl P) Q
  have hQμ : Q ≪ μ := by
    rw [hμ, add_comm]; exact Measure.AbsolutelyContinuous.add_right (Measure.AbsolutelyContinuous.refl Q) P
  set p : A → ℝ := fun x => rnDensityReal P μ x with hp
  set q : A → ℝ := fun x => rnDensityReal Q μ x with hq
  have hp0 : ∀ x, 0 ≤ p x := fun x => ENNReal.toReal_nonneg
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  have hpi : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hp1 : ∫ x, p x ∂μ = 1 := by
    show ∫ x, (P.rnDeriv μ x).toReal ∂μ = 1
    rw [Measure.integral_toReal_rnDeriv hPμ]; simp
  have hq1 : ∫ x, q x ∂μ = 1 := by
    show ∫ x, (Q.rnDeriv μ x).toReal ∂μ = 1
    rw [Measure.integral_toReal_rnDeriv hQμ]; simp
  set s : A → ℝ := fun x => Real.sqrt (p x * q x) with hs
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.sqrt_nonneg _
  have hsle : ∀ x, s x ≤ (p x + q x)/2 := fun x => by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith [hp0 x, hq0 x], ?_⟩
    nlinarith [sq_nonneg (p x - q x)]
  have hsi : Integrable s μ := by
    refine Integrable.mono' ((hpi.add hqi).div_const 2) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_sqrt.comp_aestronglyMeasurable (hpi.1.mul hqi.1))
    · rw [Real.norm_of_nonneg (hs0 x)]; exact hsle x
  have hdi : Integrable (fun x => |p x - q x|) μ := (hpi.sub hqi).abs
  set B := ∫ x, s x ∂μ with hB
  set V := ∫ x, |p x - q x| ∂μ with hV
  have hB0 : 0 ≤ B := integral_nonneg hs0
  have hV0 : 0 ≤ V := integral_nonneg fun x => abs_nonneg _
  have hB1 : B ≤ 1 := by
    have : B ≤ ∫ x, (p x + q x)/2 ∂μ := integral_mono hsi ((hpi.add hqi).div_const 2) hsle
    rw [integral_div, integral_add hpi hqi, hp1, hq1] at this; linarith
  have key : ∀ t : ℝ, 0 < t → V ≤ t * (1 - B) + (1 + B) / t := by
    intro t ht
    have pt : ∀ x, |p x - q x| ≤ (t * (p x + q x - 2 * s x) + (p x + q x + 2 * s x)/t)/2 := by
      intro x
      set a := Real.sqrt (p x)
      set b := Real.sqrt (q x)
      have ha : a^2 = p x := Real.sq_sqrt (hp0 x)
      have hb : b^2 = q x := Real.sq_sqrt (hq0 x)
      have hab : s x = a * b := Real.sqrt_mul (hp0 x) _
      have e1 : p x + q x - 2 * s x = (a-b)^2 := by rw [hab, ← ha, ← hb]; ring
      have e2 : p x + q x + 2 * s x = (a+b)^2 := by rw [hab, ← ha, ← hb]; ring
      have e3 : |p x - q x| = |a-b| * |a+b| := by
        rw [← abs_mul, ← ha, ← hb]; congr 1; ring
      rw [e1, e2, e3, ← sq_abs (a-b), ← sq_abs (a+b)]
      have : 0 ≤ (t * |a-b| - |a+b|)^2 / t := div_nonneg (sq_nonneg _) ht.le
      have e4 : (t * |a-b| - |a+b|)^2 / t = t * |a-b|^2 - 2 * (|a-b| * |a+b|) + |a+b|^2/t := by
        field_simp; ring
      linarith
    have i1 : Integrable (fun x => t * (p x + q x - 2 * s x)) μ :=
      (((hpi.add hqi).sub (hsi.const_mul 2)).const_mul t)
    have i2 : Integrable (fun x => (p x + q x + 2 * s x)/t) μ :=
      (((hpi.add hqi).add (hsi.const_mul 2)).div_const t)
    have := integral_mono hdi ((i1.add i2).div_const 2) pt
    have j1 : ∫ x, (p x + q x - 2 * s x) ∂μ = 2 - 2 * B := by
      rw [integral_sub (f := fun x => p x + q x) (g := fun x => 2 * s x) (hpi.add hqi) (hsi.const_mul 2),
        integral_add hpi hqi, integral_const_mul, hp1, hq1]; ring
    have j2 : ∫ x, (p x + q x + 2 * s x) ∂μ = 2 + 2 * B := by
      rw [integral_add (f := fun x => p x + q x) (g := fun x => 2 * s x) (hpi.add hqi) (hsi.const_mul 2),
        integral_add hpi hqi, integral_const_mul, hp1, hq1]; ring
    rw [integral_div, integral_add' i1 i2, integral_const_mul, integral_div, j1, j2] at this
    have e : (t * (2 - 2*B) + (2 + 2*B)/t)/2 = t * (1 - B) + (1 + B) / t := by field_simp
    rw [e] at this; exact this
  have hmain : V^2 ≤ 4 * (1 - B^2) := by
    rcases eq_or_lt_of_le hB1 with h | h
    · have : V ≤ 0 := by
        by_contra hc
        push Not at hc
        have := key (4 / V) (div_pos (by norm_num) hc)
        rw [h] at this
        have e : (1 + 1) / (4 / V) = V/2 := by field_simp; ring
        rw [e] at this; linarith
      have : V = 0 := le_antisymm this hV0
      rw [this, h]; norm_num
    · set u := Real.sqrt (1 - B) with hu
      set w := Real.sqrt (1 + B) with hw
      have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
      have hu2 : u^2 = 1 - B := Real.sq_sqrt (by linarith)
      have hw2 : w^2 = 1 + B := Real.sq_sqrt (by linarith)
      have := key (w/u) (div_pos hw0 hu0)
      have e : w/u * (1 - B) + (1 + B)/(w/u) = 2 * u * w := by
        rw [← hu2, ← hw2]; field_simp; ring
      rw [e] at this
      have := pow_le_pow_left₀ hV0 this 2
      calc V^2 ≤ (2*u*w)^2 := this
        _ = 4 * (u^2 * w^2) := by ring
        _ = 4 * (1 - B^2) := by rw [hu2, hw2]; ring
  have eV : fullVariation P Q = ENNReal.ofReal V :=
    (ofReal_integral_eq_lintegral_ofReal hdi (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have eB : (∫⁻ x, ENNReal.ofReal (Real.sqrt (rnDensityReal P (P + Q) x * rnDensityReal Q (P + Q) x)) ∂(P + Q))
      = ENNReal.ofReal B :=
    (ofReal_integral_eq_lintegral_ofReal hsi (Filter.Eventually.of_forall hs0)).symm
  rw [eV, eB, ← ENNReal.ofReal_pow hV0, ← ENNReal.ofReal_pow hB0]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  rw [h4, ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sq_nonneg B)]
  apply ENNReal.ofReal_le_ofReal
  linarith


end QAlgorithms.Papers.Independent.Intakenext100.P28

end


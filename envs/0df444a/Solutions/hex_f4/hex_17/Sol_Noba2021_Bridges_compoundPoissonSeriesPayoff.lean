-- Prove2me | solution 1 for Noba2021.Bridges.compoundPoissonSeriesPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:26:21.502602+00:00
-- url     : https://prove2.me/submissions/bad102b9-2cd0-45e1-9d36-22c380ebed24

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_markConvolutionAbsoluteMoment
import Theorems.hex_25.hex_55.Thm_Noba2021_Bridges_poissonCountFirstMoment
import Theorems.hex_ac.hex_28.Thm_Noba2021_Bridges_poissonFirstOrderPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (r : ℝ≥0)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    let J := Measure.sum N
    Integrable (fun z => w (x+z)) J ∧
    |(∫ z, w (x+z) ∂J)-w x-(r:ℝ)*(∫ z, w (x+z)-w x ∂μ)| ≤
      2*((L:ℝ)*(∫ z, |z| ∂μ))*(r:ℝ)^2 := by
  dsimp only
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
  let c (n : ℕ) := Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)
  let N (n : ℕ) := ENNReal.ofReal (c n) • W n
  let J := Measure.sum N
  let f (z : ℝ) := w (x+z)-w x
  let g (n : ℕ) := ∫ z, f z ∂W n
  let C := (L:ℝ)*(∫ z : ℝ, |z| ∂μ)
  have hc (n : ℕ) : 0≤c n := by unfold c; positivity
  have hC : 0≤C := mul_nonneg L.coe_nonneg (integral_nonneg (fun _ => abs_nonneg _))
  have hW := Noba2021.Bridges.markConvolutionAbsoluteMoment μ hμ
  have hPm := (Noba2021.Bridges.compoundPoissonProbabilitySeries μ r).1
  letI : IsProbabilityMeasure J := hPm
  have hf : Measurable f :=
    (hw.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const
  have hB (z : ℝ) : ‖f z‖≤(L:ℝ)*|z| := by
    have H := hw.norm_sub_le (x+z) x
    simpa only [Real.norm_eq_abs,add_sub_cancel_left,f] using H
  have hI (n : ℕ) : Integrable f (W n) := ((hW n).2.1.abs.const_mul (L:ℝ)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall hB)
  have hIF (n : ℕ) : Integrable f (N n) := (hI n).smul_measure ENNReal.ofReal_ne_top
  have hBound (n : ℕ) : (∫ z, ‖f z‖ ∂W n)≤C*n := by
    calc
      _ ≤ ∫ z, (L:ℝ)*|z| ∂W n :=
        integral_mono (hI n).norm ((hW n).2.1.abs.const_mul _) hB
      _ = (L:ℝ)*(∫ z, |z| ∂W n) := by rw [integral_const_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hW n).2.2 L.coe_nonneg).trans_eq (by unfold C; ring)
  have hG (n : ℕ) : |g n|≤C*n := by
    have H : |g n| ≤ ∫ z, ‖f z‖ ∂W n := by
      unfold g
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    exact H.trans (hBound n)
  have hNorm (n : ℕ) : (∫ z, ‖f z‖ ∂N n) = c n*(∫ z, ‖f z‖ ∂W n) := by
    unfold N
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hc n),smul_eq_mul]
  have hSum : Summable (fun n => ∫ z, ‖f z‖ ∂N n) := by
    have H := integrable_poissonMeasure_iff.mp (Noba2021.Bridges.poissonCountFirstMoment r).1
    have H' : Summable (fun n => c n*(C*n)) := by
      have hh := H.mul_left C
      simpa only [Real.norm_natCast,c,mul_left_comm C] using hh
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => (hNorm n).trans_le (mul_le_mul_of_nonneg_left (hBound n) (hc n))) H'
  have hJI : Integrable f J := integrable_sum_measure hIF hSum
  have hWJ : Integrable (fun z => w (x+z)) J := (hJI.add (integrable_const (w x))).congr
    (Eventually.of_forall (fun z => by change f z+w x=w (x+z); unfold f; ring))
  have hJ : (∫ z, f z ∂J) = ∫ n, g n ∂poissonMeasure r := by
    rw [integral_sum_measure (μ:=N) hJI,integral_poissonMeasure]
    apply tsum_congr
    intro n
    unfold N g
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hc n),smul_eq_mul]
  have hg0 : g 0=0 := by
    change (∫ z, f z ∂Measure.dirac (0:ℝ))=0
    rw [integral_dirac]
    simp [f]
  have hg1 : g 1 = ∫ z, f z ∂μ := by
    change (∫ z, f z ∂(Measure.dirac 0 ∗ μ))=_
    simp
  have H := Noba2021.Bridges.poissonFirstOrderPayoff r g C hC
    (Noba2021.Bridges.poissonCountFirstMoment r).1 hg0 hG
  rw [← hJ,hg1] at H
  have hF : (∫ z, f z ∂J)=(∫ z, w (x+z) ∂J)-w x := by
    unfold f
    rw [integral_sub hWJ (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [hF] at H
  exact ⟨hWJ,H⟩

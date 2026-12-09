-- Prove2me | solution 1 for Noba2021.Bridges.compoundPoissonProbabilitySeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:16:34.213865+00:00
-- url     : https://prove2.me/submissions/25f356be-23a4-4966-8296-963330920984

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    IsProbabilityMeasure (Measure.sum N) ∧
      ∀ ξ : ℝ, charFun (Measure.sum N) ξ =
        Complex.exp ((↑(r:ℝ):ℂ)*(charFun μ ξ-1)) := by
  dsimp only
  let R : ℝ := r
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
  let c (n : ℕ) := Real.exp (-R)*R^n/(n.factorial:ℝ)
  let N (n : ℕ) := ENNReal.ofReal (c n) • W n
  let J := Measure.sum N
  have hc (n : ℕ) : 0≤c n := by unfold c R; positivity
  have hW (n : ℕ) : IsProbabilityMeasure (W n) := by
    induction n with
    | zero => change IsProbabilityMeasure (Measure.dirac (0:ℝ)); infer_instance
    | succ n ih =>
      letI : IsProbabilityMeasure (W n) := ih
      change IsProbabilityMeasure (W n∗μ)
      constructor
      change (Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((W n).prod μ)) univ=1
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,← univ_prod_univ,Measure.prod_prod,ih.measure_univ,measure_univ,mul_one]
  have hmass : J univ=1 := by
    change (Measure.sum N) univ=1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have H (n : ℕ) : N n univ=ENNReal.ofReal (c n) := by
      simp only [N,Measure.smul_apply,(hW n).measure_univ,smul_eq_mul,mul_one]
    simp_rw [H]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc,
      show (fun n => c n) = fun n => Real.exp (-R)*(R^n/(n.factorial:ℝ)) from funext (fun n => by unfold c; ring),
      tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp R).tsum_eq,← Real.exp_eq_exp_ℝ,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]
    simpa only [c,mul_div_assoc] using (NormedSpace.expSeries_div_summable R).mul_left (Real.exp (-R))
  letI : IsProbabilityMeasure J := ⟨hmass⟩
  refine ⟨inferInstance,fun ξ => ?_⟩
  have hWc (n : ℕ) : charFun (W n) ξ=(charFun μ ξ)^n := by
    induction n with
    | zero => simp [W,charFun_dirac]
    | succ n ih =>
      have hFn : IsFiniteMeasure (W n) := ⟨by rw [(hW n).measure_univ]; exact ENNReal.one_lt_top⟩
      change charFun (W n∗μ) ξ=_
      exact (@charFun_conv ℝ _ (W n) μ _ _ _ _ hFn inferInstance ξ).trans (by rw [ih,pow_succ])
  let g (z : ℝ) := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
  have hg : Integrable g J :=
    Integrable.of_bound (by unfold g; fun_prop) 1 (Eventually.of_forall (fun z => by
      change ‖Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)‖ ≤ 1
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
  change charFun J ξ=_
  rw [charFun_apply_real]
  change (∫ z, g z ∂J)=_
  rw [integral_sum_measure (μ:=N) hg]
  have H (n : ℕ) : (∫ z, g z ∂N n) =
      (Real.exp (-R):ℂ)*(((R:ℂ)*charFun μ ξ)^n/(n.factorial:ℂ)) := by
    rw [show N n=ENNReal.ofReal (c n) • W n from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (hc n),show (∫ z, g z ∂W n)=charFun (W n) ξ from (charFun_apply_real ξ).symm,hWc]
    simp only [Complex.real_smul,c,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,mul_pow]
    ring
  simp_rw [H]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((R:ℂ)*charFun μ ξ)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_add]
  congr 1
  ring

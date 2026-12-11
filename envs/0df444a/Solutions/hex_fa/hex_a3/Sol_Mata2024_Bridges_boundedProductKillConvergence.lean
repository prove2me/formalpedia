-- Prove2me | solution 1 for Mata2024.Bridges.boundedProductKillConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:13:24.972753+00:00
-- url     : https://prove2.me/submissions/744ea1f6-6d15-4858-92a0-17940e9660d9

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (Y : (Ω×ℝ)→ℝ) (Yn : ℕ→(Ω×ℝ)→ℝ)
    (T : Ω→ℝ≥0∞) (Tn : ℕ→Ω→ℝ≥0∞)
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)) ∧ ∀ n, Tn n ω ≤ T ω)
    (hTY : ∀ n, Measurable (Tn n)) (hMY : ∀ n, Measurable (Yn n))
    (f : ℝ→ℝ) (hf : Measurable f) (hF : ∀ y, ‖f y‖ ≤ C)
    (hL : ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))),
      Tendsto (fun n => f (Yn n z)) atTop (𝓝 (f (Y z)))) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (A : Ω→ℝ≥0∞) (B : Ω×ℝ→ℝ) (z : Ω×ℝ) :=
      if (z.2.toNNReal : ℝ≥0∞) < A z.1 then Real.exp (-α*z.2)*f (B z) else 0
    Tendsto (fun n => ∫ z, K (Tn n) (Yn n) z ∂μ) atTop (𝓝 (∫ z, K T Y z ∂μ)) := by
  dsimp only
  let μ := volume.restrict (Ici (0:ℝ))
  let K (A : Ω→ℝ≥0∞) (B : Ω×ℝ→ℝ) (z : Ω×ℝ) :=
    if (z.2.toNNReal : ℝ≥0∞) < A z.1 then Real.exp (-α*z.2)*f (B z) else 0
  have hexp : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
  have hBi : Integrable (fun z : Ω×ℝ => Real.exp (-α*z.2)*C) (P.prod μ) :=
    (hexp.mul_const C).comp_snd P
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae hT
  have hp : ∀ᵐ z ∂(P.prod μ), Tendsto (fun n => K (Tn n) (Yn n) z) atTop (𝓝 (K T Y z)) := by
    filter_upwards [hL,hLift] with z hz ht
    by_cases h : (z.2.toNNReal : ℝ≥0∞) < T z.1
    · have hE := ht.1.eventually (Ioi_mem_nhds h)
      rw [show K T Y z = Real.exp (-α*z.2)*f (Y z) from if_pos h]
      refine (tendsto_const_nhds.mul hz).congr' ?_
      filter_upwards [hE] with n hn
      exact (if_pos hn).symm
    · rw [show K T Y z = 0 from if_neg h]
      exact tendsto_const_nhds.congr (fun n => (if_neg (fun hn => h (hn.trans_le (ht.2 n)))).symm)
  have hm (n : ℕ) : Measurable (K (Tn n) (Yn n)) := by
    have hτ : Measurable (fun z : Ω×ℝ => (z.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    exact Measurable.ite (measurableSet_lt hτ ((hTY n).comp measurable_fst))
      (((measurable_snd.const_mul (-α)).exp).mul (hf.comp (hMY n))) measurable_const
  have hB (n : ℕ) (z : Ω×ℝ) : ‖K (Tn n) (Yn n) z‖ ≤ Real.exp (-α*z.2)*C := by
    unfold K
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hF _) (Real.exp_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) hC
  exact tendsto_integral_filter_of_dominated_convergence (fun z : Ω×ℝ => Real.exp (-α*z.2)*C)
    (Eventually.of_forall (fun n => (hm n).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all _ (hB n))) hBi hp

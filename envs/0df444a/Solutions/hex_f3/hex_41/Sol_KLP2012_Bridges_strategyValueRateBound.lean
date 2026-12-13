-- Prove2me | solution 1 for KLP2012.Bridges.strategyValueRateBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:14:16.298998+00:00
-- url     : https://prove2.me/submissions/39e3c3d6-0e08-4c9c-b767-4388aec31d9f

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x δ : ℝ) (hq : 0<q) (ell : ℝ≥0 → Ω → ℝ)
    (hl : AdmissibleRate X x δ ell) :
    0 ≤ strategyValue X q x δ ell ∧ strategyValue X q x δ ell ≤ δ/q := by
  haveI := X.isProbability
  have hnn (t : ℝ) (ω : Ω) : 0≤ Real.exp (-q*t)*ell t.toNNReal ω :=
    mul_nonneg (Real.exp_nonneg _) (hl.2.1 _ _).1
  let s (ω : Ω) := {t : ℝ | 0≤t ∧ ENNReal.ofReal t<KLP2012.ruinTime X x ell ω}
  let f (ω : Ω) := ∫ t in s ω, Real.exp (-q*t)*ell t.toNNReal ω
  have hfn (ω : Ω) : 0 ≤ f ω := integral_nonneg (fun t=>hnn t ω)
  have hI : IntegrableOn (fun t : ℝ=>Real.exp (-q*t)*δ) (Ici 0) := by
    rw [IntegrableOn,←restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mul_const δ
  have hL : (∫ t in Ici (0:ℝ),Real.exp (-q*t)*δ) = δ/q := by
    rw [←restrict_Ioi_eq_restrict_Ici,integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    simp [div_eq_mul_inv,mul_comm]
  have hfb (ω : Ω) : f ω≤δ/q := by
    have hs : s ω ⊆ Ici 0 := fun _ h=>h.1
    refine (integral_mono_of_nonneg (ae_of_all _ (fun t=>hnn t ω))
      (hI.mono_set hs) (ae_of_all _ (fun t=>mul_le_mul_of_nonneg_left (hl.2.1 _ _).2 (Real.exp_nonneg _)))).trans ?_
    rw [←hL]
    exact setIntegral_mono_set hI (ae_of_all _ (fun t=>mul_nonneg (Real.exp_nonneg _) ((hl.2.1 0 ω).1.trans (hl.2.1 0 ω).2)))
      (ae_of_all _ hs)
  change (0 ≤ ∫ ω, f ω ∂P) ∧ ((∫ ω, f ω ∂P) ≤ δ/q)
  refine ⟨integral_nonneg hfn,?_⟩
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
    integral_mono_of_nonneg (ae_of_all P hfn) (integrable_const (δ/q)) (ae_of_all P hfb)

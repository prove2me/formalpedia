-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensitySuppression
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:46:33.06514+00:00
-- url     : https://prove2.me/submissions/40c2d785-4852-4cd2-90d6-fd413c97c070

import Theorems.hex_b5.hex_68.Thm_Kyprianou_Ch06_WorkerA_bertIndependentLevelCompoundPoissonCrossingBound
import Theorems.hex_a5.hex_4a.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedMarkExponentialChords
import Theorems.hex_59.hex_88.Thm_Kyprianou_Ch06_WorkerA_bertNonnegativeCompoundPoissonLaplace
import Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_WorkerA_bertSignedCompoundPoissonIndependentLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A comparison of capped moments gives exponential suppression for signed finite jump intensity. -/
theorem solution (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 < x) (hG : ∀ᵐ x ∂G, 0 ≤ x)
    (r s : NNReal) (B : Real → Real)
    (hB : ∀ᵐ x ∂F,
      (r : Real) * (Real.exp 1 - 1) *
        (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal -
      (s : Real) * (1 - Real.exp (-1)) *
        (∫⁻ u, ENNReal.ofReal (min x u) ∂G).toReal ≤ -B x * x) :
    KSATSingleFlip.Connect.compoundPoisson
      ((r : ENNReal) • F + ((s : ENNReal) • G).map (fun x : Real => -x))
      (Ioi 0) ≤
      (r : ENNReal) * ∫⁻ x, ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂F := by
  let C := KSATSingleFlip.Connect.compoundPoisson ((s : ENNReal) • G)
  letI : IsFiniteMeasure ((r : ENNReal) • F) := ⟨by simp [Measure.smul_apply]⟩
  letI : IsFiniteMeasure ((s : ENNReal) • G) := ⟨by simp [Measure.smul_apply]⟩
  letI : IsProbabilityMeasure C := ⟨KSATSingleFlip.Connect.compound_poisson_probability _⟩
  have hC : ∀ᵐ y ∂C, 0 ≤ y :=
    (Kyprianou.Ch06.WorkerA.bertNonnegativeCompoundPoissonLaplace G hG s 0 le_rfl).1
  rw [Kyprianou.Ch06.WorkerA.bertSignedCompoundPoissonIndependentLaw,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have he : (fun p : Real × Real => p.1-p.2) ⁻¹' Ioi (0 : Real) =
      {p : Real × Real | p.2 < p.1} := by
    ext p
    simp [sub_pos]
  rw [he]
  calc
    _ ≤ _ := Kyprianou.Ch06.WorkerA.bertIndependentLevelCompoundPoissonCrossingBound F C hF hC r
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hF,hB] with x hx hBx
      have hl := (Kyprianou.Ch06.WorkerA.bertNonnegativeCompoundPoissonLaplace G hG s (1/x)
        (by positivity)).2
      change (∫⁻ y, ENNReal.ofReal (Real.exp (-(1/x)*y)) ∂C) = _ at hl
      have harg (y : Real) : -(1/x)*y = -y/x := by ring
      simp_rw [harg] at hl
      rw [hl]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc,← Real.exp_add]
      gcongr
      have hp := (Kyprianou.Ch06.WorkerA.bertIntegratedMarkExponentialChords F
        (hF.mono fun _ h => h.le) x hx).1
      have hn := (Kyprianou.Ch06.WorkerA.bertIntegratedMarkExponentialChords G hG x hx).2
      have hpn := mul_le_mul_of_nonneg_left hp r.coe_nonneg
      have hnn := mul_le_mul_of_nonneg_left hn s.coe_nonneg
      have hdiv := (div_le_div_iff_of_pos_right hx).2 hBx
      rw [mul_div_cancel_right₀ _ hx.ne'] at hdiv
      rw [sub_div] at hdiv
      rw [← mul_div_assoc] at hpn hnn
      set p := (∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal
      set q := (∫⁻ u, ENNReal.ofReal (Real.exp (-u / x)) ∂G).toReal
      set a := (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal
      set b := (∫⁻ u, ENNReal.ofReal (min x u) ∂G).toReal
      ring_nf at hpn hnn hdiv ⊢
      linarith only [hpn,hnn,hdiv]

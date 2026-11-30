-- Prove2me | solution 1 for Kyprianou.Ch06.stableSupremumMittagLeffler
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:23:35.555996+00:00
-- url     : https://prove2.me/submissions/4eca7e91-58c7-4498-b533-12d7d6aa89ea

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_23.hex_c1.Thm_Kyprianou_Ch06_stableLaplaceLawNoPositiveLevyMass
import Theorems.hex_dd.hex_cb.Thm_Kyprianou_Ch06_stableSupremumExponentialClockTransform
import Theorems.hex_03.hex_c2.Thm_Kyprianou_Ch06_mittagLefflerRealLaplaceContinuous
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06 FractionalCalc
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    (∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        Real.exp (-theta * runningMaximum X t omega) ∂P) =
        ∑' n : Nat,
          ((-theta * ((t : Real) ^ (1 / alpha))) ^ n) /
            Real.Gamma (1 + (n : Real) / alpha)) := by
  obtain ⟨b,sigma2,nu,hT⟩ := WorkerA.realLevyTripletExists P X hX
  have ha : 0 < alpha := by linarith [hAlpha.1]
  have hneg := stableLaplaceLawNoPositiveLevyMass P X alpha ha hX hStable b sigma2 nu hT
  intro t theta htheta
  let rho := 1 / alpha
  have hrho : 0 < rho := one_div_pos.mpr ha
  let f (x : ℝ) := ∫ w, Real.exp (-theta * runningMaximum X x.toNNReal w) ∂P
  let g (x : ℝ) := mittagLefflerOne rho (-theta*x^rho)
  obtain ⟨hf,hfbd,hclock⟩ :=
    stableSupremumExponentialClockTransform P X alpha ha hX hStable b sigma2 nu hT hneg
      theta htheta
  obtain ⟨hg,hgLap⟩ := mittagLefflerRealLaplaceContinuous rho theta hrho htheta
  have hfg : ∀ x : ℝ, 0 < x → f x = g x := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq_signed f g
      (theta ^ (1/rho)) hf.continuousOn (hg.mono Ioi_subset_Ici_self)
    intro p hp
    have hp0 : 0 < p := (Real.rpow_nonneg htheta _).trans_lt hp
    have hfi : IntegrableOn (fun x => Real.exp (-p*x)*f x) (Ioi 0) := by
      apply Integrable.mono' (integrableOn_exp_mul_Ioi (show -p < 0 by linarith) 0)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf).aestronglyMeasurable
      filter_upwards [] with x
      change ‖Real.exp (-p*x)*f x‖ ≤ Real.exp (-p*x)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (hfbd x).1]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hfbd x).2
    have hq := hclock p hp0
    change (∫ x, f x ∂volume.withDensity (exponentialPDF p)) = _ at hq
    have hm : Measurable (exponentialPDF p) := (measurable_exponentialPDFReal p).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hq
    have he : (fun x : ℝ => (exponentialPDF p x).toReal • f x) =
        (Ici (0:ℝ)).indicator (fun x => p*(Real.exp (-p*x)*f x)) := by
      funext x
      by_cases hx : 0 ≤ x
      · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal
          (mul_nonneg hp0.le (Real.exp_pos _).le), indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),smul_eq_mul]
        ring
      · rw [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero,
          zero_smul, indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
    rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_const_mul] at hq
    refine ⟨hfi,(hgLap p hp).1,?_⟩
    rw [(hgLap p hp).2]
    have hr : p^(rho-1) = p^rho / p := by
      rw [Real.rpow_sub hp0,Real.rpow_one]
    rw [hr]
    dsimp [rho] at hq ⊢
    have hd : p^(1/alpha)+theta ≠ 0 :=
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp0 _) htheta).ne'
    apply (mul_left_cancel₀ hp0.ne')
    rw [hq]
    field_simp
  have he0 : f 0 = g 0 := by
    have hcl : 0 ∈ closure (Ioi (0:ℝ)) := by simp [closure_Ioi]
    have heq : EqOn f g (Ioi 0) := fun x hx => hfg x hx
    exact (heq.of_subset_closure hf.continuousOn hg Ioi_subset_Ici_self
      (by rw [closure_Ioi])) (by simp : (0:ℝ) ∈ Ici 0)
  have hft : f (t:ℝ) = g (t:ℝ) := by
    by_cases ht : t=0
    · simpa [ht] using he0
    · exact hfg _ (by exact_mod_cast (pos_iff_ne_zero.mpr ht))
  dsimp [f,g,rho] at hft
  rw [Real.toNNReal_coe] at hft
  rw [hft,mittagLefflerOne,mittagLeffler]
  apply tsum_congr
  intro n
  congr 2 <;> ring

-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.unrestrictedPotentialDensity_nonnegativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:20.285553+00:00
-- url     : https://prove2.me/submissions/d40ceb4d-8245-4d07-8081-99db6e3964bc

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (ψ W : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hW : IsQScale ψ q W)
    (hRoot : ∀ p ≥ 0, IsScaleTransformDomainBridge ψ p)
    (hPhi : DifferentiableAt ℝ (Phi ψ) q)
    (hMono : MonotoneOn (tiltedScale (Phi ψ q) W) (Ici (0 : ℝ))) :
    ∀ z : ℝ, 0 ≤ unrestrictedPotentialDensity ψ q W z := by
  let c := Phi ψ q
  let V := tiltedScale c W
  have hc0 : 0 ≤ c := (hRoot q hq.le).1.2.1.1
  have hV0 (x : ℝ) : 0 ≤ V x := mul_nonneg (Real.exp_nonneg _) (hW.2.2.1 x)
  have hb (x : ℝ) (hx : 0 ≤ x) (s : ℝ) (hs : 0 < s) :
      Real.exp (-s*x) * V x ≤ s / (ψ (c+s) - q) := by
    have hβ : 0 ≤ c+s := add_nonneg hc0 hs.le
    have hς : Phi ψ q < c+s := by linarith
    obtain ⟨hInt,hLap⟩ := hW.2.2.2.2.2 (c+s) hβ hς
    have heq (t : ℝ) : Real.exp (-s*t) * V t = Real.exp (-(c+s)*t) * W t := by
      change Real.exp (-s*t) * (Real.exp (-c*t) * W t) = _
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hVi : IntegrableOn (fun t : ℝ => Real.exp (-s*t) * V t) (Ioi 0) volume := by
      simp_rw [heq]
      exact hInt
    have hTail := hVi.mono_set (Ioi_subset_Ioi hx)
    have hExp : IntegrableOn (fun t : ℝ => Real.exp (-s*t)) (Ioi x) volume :=
      integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) x
    have hLe : (∫ t in Ioi x, Real.exp (-s*t) * V x) ≤
        ∫ t in Ioi x, Real.exp (-s*t) * V t := by
      apply integral_mono_ae (hExp.mul_const (V x)) hTail
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact mul_le_mul_of_nonneg_left
        (hMono (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans ht.le)) ht.le) (Real.exp_nonneg _)
    have hUpper : (∫ t in Ioi x, Real.exp (-s*t) * V t) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) * V t :=
      setIntegral_mono_set hVi (Eventually.of_forall fun x => mul_nonneg (Real.exp_nonneg _) (hV0 x))
        (Eventually.of_forall fun t ht => Ioi_subset_Ioi hx ht)
    have hcalc : (∫ t in Ioi x, Real.exp (-s*t) * V x) =
        (Real.exp (-s*x) * V x) / s := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
      simp only [neg_div_neg_eq]
      ring
    have h := hLe.trans hUpper
    rw [hcalc] at h
    simp_rw [heq] at h
    rw [hLap] at h
    have hr := (div_le_iff₀ hs).mp h
    rw [heq]
    simpa only [div_eq_inv_mul] using hr
  have hUpper (x : ℝ) (hx : 0 ≤ x) : V x ≤ deriv (Phi ψ) q := by
    have hS : Tendsto (fun p : ℝ => (Phi ψ p - c) / (p-q)) (𝓝[>] q)
        (𝓝 (deriv (Phi ψ) q)) := by
      have h := hPhi.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE q)
      convert h using 1
      funext p
      rw [slope_def_field]
    have hF : Tendsto (fun p : ℝ => Real.exp (-(Phi ψ p - c)*x) * V x) (𝓝[>] q) (𝓝 (V x)) := by
      have hφ0 : Tendsto (Phi ψ) (𝓝[>] q) (𝓝 c) :=
        hPhi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hE := (hφ0.sub_const c).neg.mul_const x
      have hh := ((Real.continuous_exp.continuousAt.tendsto).comp hE).mul_const (V x)
      simpa only [Function.comp_def, sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul] using hh
    apply le_of_tendsto_of_tendsto hF hS
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hq_p : q < p := hp
    have hp0 : 0 ≤ p := (hq.trans hq_p).le
    have hRp := (hRoot p hp0).1.2.1
    have hpRoot : ψ (Phi ψ p) = p := hRp.2
    have hG : c < Phi ψ p := (hRoot q hq.le).2 _ hRp.1 |>.mpr (by rwa [hpRoot])
    have h := hb x hx (Phi ψ p - c) (sub_pos.mpr hG)
    rw [add_sub_cancel] at h
    simpa only [hpRoot] using h
  have hd0 : 0 ≤ deriv (Phi ψ) q := (hV0 0).trans (hUpper 0 le_rfl)
  intro z
  by_cases hz : z ≤ 0
  · have h := hUpper (-z) (neg_nonneg.mpr hz)
    have he := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(c*z)))
    have hV : V (-z) * Real.exp (-(c*z)) = W (-z) := by
      change Real.exp (-c * (-z)) * W (-z) * Real.exp (-(c*z)) = W (-z)
      rw [mul_right_comm, ← Real.exp_add, show -c * (-z) + -(c*z) = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hV] at he
    unfold unrestrictedPotentialDensity
    exact sub_nonneg.mpr (by simpa only [c, neg_mul] using he)
  · have hp : 0 < z := lt_of_not_ge hz
    unfold unrestrictedPotentialDensity
    rw [hW.2.1 _ (neg_neg_of_pos hp), sub_zero]
    exact mul_nonneg hd0 (Real.exp_nonneg _)

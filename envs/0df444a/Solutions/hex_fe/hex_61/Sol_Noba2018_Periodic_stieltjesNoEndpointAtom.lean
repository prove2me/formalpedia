-- Prove2me | solution 1 for Noba2018.Periodic.stieltjesNoEndpointAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:00.077704+00:00
-- url     : https://prove2.me/submissions/5a07c844-4e4d-4ab6-8195-a8d1d67b1dab

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (u : A → ℝ) (hu : Measurable u) (hb : ∀ a, u a ∈ Icc (0:ℝ) 1)
    (R : ℝ → ℝ) (c l : ℝ) (hc : 0 ≤ c)
    (hI : ∀ s > 0, Integrable (fun a => (1+(s-1)*u a)⁻¹) ν)
    (hR : ∀ s > 0, R s = c + ∫ a, (1+(s-1)*u a)⁻¹ ∂ν)
    (hlim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 l)) :
    ν {a | u a = 1} = 0 := by
  let B : Set A := {a | u a = 1}
  have hB : MeasurableSet B := hu (measurableSet_singleton 1)
  have hbound (s : ℝ) (hs : 0 < s) : ν.real B ≤ R s*s := by
    have hpos (a : A) : 0 ≤ (1+(s-1)*u a)⁻¹ := by
      apply inv_nonneg.mpr
      nlinarith [mul_nonneg hs.le (hb a).1,(hb a).2]
    have hBval : (∫ a in B, (1+(s-1)*u a)⁻¹ ∂ν) = ν.real B/s := by
      have hEq : (∫ a in B, (1+(s-1)*u a)⁻¹ ∂ν) = ∫ _a in B, s⁻¹ ∂ν := by
        apply setIntegral_congr_fun hB
        intro a ha
        change u a = 1 at ha
        simp only [ha,mul_one]
        congr 1
        ring
      rw [hEq,setIntegral_const,smul_eq_mul,div_eq_mul_inv]
    have hle : ν.real B/s ≤ ∫ a, (1+(s-1)*u a)⁻¹ ∂ν := by
      rw [← hBval]
      exact setIntegral_le_integral (hI s hs) (Filter.Eventually.of_forall hpos)
    apply (div_le_iff₀ hs).mp
    rw [hR s hs]
    linarith
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun s : ℝ => R s*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hlim.mul ht
  have hm : ν.real B = 0 := by
    refine le_antisymm (ge_of_tendsto hh ?_) (ENNReal.toReal_nonneg)
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi (0:ℝ))] with s hs
    exact hbound s hs
  change ν B = 0
  exact ((ENNReal.toReal_eq_zero_iff (ν B)).mp hm).resolve_right (measure_ne_top ν B)


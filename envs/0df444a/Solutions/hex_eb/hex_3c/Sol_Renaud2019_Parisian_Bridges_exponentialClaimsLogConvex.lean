-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.exponentialClaimsLogConvex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:23.478835+00:00
-- url     : https://prove2.me/submissions/873fb45f-f76d-4ac4-b8f3-43b65a3934f8

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (d lam μ : ℝ)
    (hmodel : ExponentialClaims L d lam μ) : LogConvexTail L := by
  obtain ⟨_, hlam, hμ, _, _, hν, _⟩ := hmodel
  have he (x : ℝ) (hx : 0 < x) :
      LoeffenRenaud2010.jumpTail L.ν x = lam*Real.exp (-μ*x) := by
    rw [LoeffenRenaud2010.jumpTail, hν, withDensity_apply _ measurableSet_Iio]
    have hi : IntegrableOn (fun z : ℝ => lam*μ*Real.exp (μ*z)) (Iio (-x)) :=
      ((integrableOn_exp_mul_Iic hμ (-x)).mono_set Iio_subset_Iic_self).const_mul _
    have hpos : ∀ᵐ z ∂(volume.restrict (Iio (-x))), 0 ≤ lam*μ*Real.exp (μ*z) :=
      Eventually.of_forall (fun _ => by positivity)
    have hEq :
        (∫⁻ z in Iio (-x), if z < 0 then ENNReal.ofReal (lam*μ*Real.exp (μ*z)) else 0) =
        ∫⁻ z in Iio (-x), ENNReal.ofReal (lam*μ*Real.exp (μ*z)) := by
      apply setLIntegral_congr_fun measurableSet_Iio
      intro z hz
      exact if_pos ((mem_Iio.mp hz).trans (neg_lt_zero.mpr hx))
    rw [hEq, ← integral_eq_lintegral_of_nonneg_ae hpos hi.aestronglyMeasurable,
      integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hμ]
    rw [mul_neg]
    field_simp [hμ.ne']
    <;> ring
  refine Or.inr ⟨fun x hx => by rw [he x hx]; positivity, ?_⟩
  let f (x : ℝ) := Real.log lam - μ*x
  have hf : ConvexOn ℝ (Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    dsimp [f]
    apply le_of_eq
    linear_combination -Real.log lam * hab
  exact hf.congr (fun x hx => by
    change Real.log lam - μ*x = Real.log (LoeffenRenaud2010.jumpTail L.ν x)
    rw [he x hx, Real.log_mul hlam.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring)

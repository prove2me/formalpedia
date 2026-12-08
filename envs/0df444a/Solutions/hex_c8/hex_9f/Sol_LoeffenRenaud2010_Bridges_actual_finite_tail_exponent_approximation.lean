-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_tail_exponent_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:04:41.75386+00:00
-- url     : https://prove2.me/submissions/6a915de0-4cd0-444c-ac95-e00a84c9b2cb

import Theorems.hex_43.hex_f0.Thm_LoeffenRenaud2010_Bridges_compensated_shifted_levy_as_tail
import Theorems.hex_c5.hex_8b.Thm_LoeffenRenaud2010_Bridges_compensated_shifted_levy_kernel_limit
import Theorems.hex_91.hex_ca.Thm_LoeffenRenaud2010_Bridges_compensated_exponential_gaussian_laplace
import Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    let r := fun n : ℕ => (n : ℝ)+1
    let δ := fun n => (r n)⁻¹
    let z := fun n (y : ℝ) => min (y+δ n) 0
    let η := fun n => (X.ν.restrict (Iio (-(δ n)))).map (fun y => y+δ n)
    let w := fun n => X.σ^2*(r n)^2/2
    let T := fun n (x : ℝ) => LoeffenRenaud2010.jumpTail (η n) x + w n*Real.exp (-(r n)*x)
    let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
    let d := fun n => X.c-(∫ y in Iio (0 : ℝ), z n y*c y ∂X.ν) + w n/r n
    ∀ θ > 0, Tendsto (fun n => θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y)))
      atTop (𝓝 (X.ψ θ)) := by
  dsimp only
  let r := fun n : ℕ => (n : ℝ)+1
  let δ := fun n => (r n)⁻¹
  let z := fun n (y : ℝ) => min (y+δ n) 0
  let η := fun n => (X.ν.restrict (Iio (-(δ n)))).map (fun y => y+δ n)
  let w := fun n => X.σ^2*(r n)^2/2
  let T := fun n (x : ℝ) => LoeffenRenaud2010.jumpTail (η n) x + w n*Real.exp (-(r n)*x)
  let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
  let d := fun n => X.c-(∫ y in Iio (0 : ℝ), z n y*c y ∂X.ν)+w n/r n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrT : Tendsto r atTop atTop := by
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hδ (n : ℕ) : 0 < δ n := inv_pos.mpr (hr n)
  have hδT : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hrT
  intro θ hθ
  have hj := LoeffenRenaud2010.Bridges.compensated_shifted_levy_kernel_limit X.ν θ hθ.le X.ν_integrable
    δ (fun n => (hδ n).le) hδT
  obtain ⟨hg,hgT⟩ := LoeffenRenaud2010.Bridges.compensated_exponential_gaussian_laplace X.σ θ hθ.le
  let G := fun a : ℝ => (X.σ^2*a^3/2)*(∫ y in Ioi (0 : ℝ),
    Real.exp (-a*y)*(Real.exp (-θ*y)-1+θ*y))
  let J := fun n => ∫ y in Iio (0 : ℝ), Real.exp (θ*z n y)-1-θ*z n y*c y ∂X.ν
  have hLim : Tendsto (fun n => X.c*θ + G (r n)+J n) atTop (𝓝 (X.ψ θ)) := by
    have H := ((hgT.comp hrT).const_add (X.c*θ)).add hj
    have hEq : X.ψ θ = X.c*θ+X.σ^2*θ^2/2+
        (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*c y ∂X.ν) := by
      unfold SpectrallyNegativeLevy.ψ laplaceExponent
      congr 1
      apply setIntegral_congr_fun measurableSet_Iio
      intro y hy
      have hh : y ∈ (Ioo (-1 : ℝ) 1) ↔ y ∈ Iio (0 : ℝ) ∩ Ioi (-1 : ℝ) := by
        exact ⟨fun h => ⟨hy,h.1⟩,fun h => ⟨h.2,(mem_Iio.mp hy).trans zero_lt_one⟩⟩
      by_cases h : y ∈ Ioo (-1 : ℝ) 1
      · simp [c,Set.indicator_of_mem h,Set.indicator_of_mem (hh.mp h)]
      · simp [c,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hh.mpr h)]
    rw [hEq]
    exact H
  have hK (n : ℕ) : IntegrableOn (fun y => Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail (η n) y)
      (Ioi 0) := by
    have H := LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail X.ν (δ n) (hδ n) X.ν_integrable
    have hf : η n univ < ⊤ := H.1
    have hm : Measurable (LoeffenRenaud2010.jumpTail (η n)) := by
      have hh : Antitone (LoeffenRenaud2010.jumpTail (η n)) := fun a b hab =>
        ENNReal.toReal_mono ((measure_mono (subset_univ (Iio (-a)))).trans_lt hf).ne
          (measure_mono (Iio_subset_Iio (neg_le_neg hab)))
      exact hh.measurable
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0).const_mul ((η n univ).toReal)).mono'
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul hm).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y => by
      change ‖Real.exp (-θ*y)*((η n) (Iio (-y))).toReal‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg),mul_comm]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono hf.ne (measure_mono (subset_univ _))) (Real.exp_nonneg _))
  apply hLim.congr'
  refine Eventually.of_forall fun n => ?_
  have hshift := LoeffenRenaud2010.Bridges.compensated_shifted_levy_as_tail X.ν (δ n) θ (hδ n) hθ X.ν_integrable
  change J n = -θ*(∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*LoeffenRenaud2010.jumpTail (η n) x)-
    θ*(∫ y in Iio (0 : ℝ), z n y*c y ∂X.ν) at hshift
  have ht : 0 < θ+r n := add_pos hθ (hr n)
  have hgI : IntegrableOn (fun y => w n*Real.exp (-(θ+r n)*y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).const_mul _
  have HE : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y) =
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail (η n) y)+w n/(θ+r n) := by
    have htE : (∫ y in Ioi (0 : ℝ), Real.exp (-(θ+r n)*y)) = (θ+r n)⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos ht)]
      simp only [mul_zero,Real.exp_zero,div_eq_mul_inv,inv_neg,neg_mul_neg,one_mul]
    simp_rw [show ∀ y, Real.exp (-θ*y)*T n y =
      Real.exp (-θ*y)*LoeffenRenaud2010.jumpTail (η n) y+w n*Real.exp (-(θ+r n)*y) from
        fun y => by dsimp [T]; rw [show -(θ+r n)*y = -θ*y+(-(r n)*y) by ring,Real.exp_add]; ring]
    rw [integral_add (hK n) hgI,integral_const_mul,htE,div_eq_mul_inv]
  change X.c*θ+G (r n)+J n = θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y))
  rw [hshift,HE,show G (r n) = (X.σ^2*θ^2/2)*(r n/(r n+θ)) from hg _ (hr n)]
  dsimp [d,w]
  have htr : θ + r n = r n + θ := add_comm _ _
  rw [htr]
  field_simp [(hr n).ne',(by linarith [hr n] : 0 < r n+θ).ne'] <;> ring

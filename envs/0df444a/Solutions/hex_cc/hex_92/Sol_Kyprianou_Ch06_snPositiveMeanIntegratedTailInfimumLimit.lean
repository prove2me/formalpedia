-- Prove2me | solution 1 for Kyprianou.Ch06.snPositiveMeanIntegratedTailInfimumLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:05:26.014758+00:00
-- url     : https://prove2.me/submissions/3836823f-d1a2-4172-b1f2-16cee365a9e8

import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Theorems.hex_8b.hex_cf.Thm_Kyprianou_Ch06_convexLaplaceExponentInfimumSlope
import Theorems.hex_4b.hex_c1.Thm_Kyprianou_Ch06_snPositiveMeanInfimumLimit
import Theorems.hex_c3.hex_dd.Thm_Kyprianou_Ch06_snLaplaceExponentIntegratedTail
import Theorems.hex_37.hex_18.Thm_Kyprianou_Ch06_integratedTailKernelTendsToZero
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06 AvramDividend.Classical
set_option autoImplicit false

/-- The positive-mean infimum transform expressed using the integrated negative Lévy tail. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F) (mu : ℝ)
    (hMean : Integrable (L.X 1) P ∧
      (∫ w, L.X 1 w ∂P) = mu ∧ 0 < mu)
    (hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) L.ν) :
    let g := fun t : ℝ => (L.ν (Iio (-t))).toReal
    (L.c + (∫ y in Iic (-1:ℝ),y ∂L.ν) = mu) ∧
    ∀ q : ℝ, 0 < q →
      (L.ψ q / q = mu + L.σ^2*q/2 + (∫ t in Ioi 0,(1-Real.exp (-q*t))*g t)) ∧
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (q * sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P)
        atTop (nhds (mu/(mu+L.σ^2*q/2 + ∫ t in Ioi 0,(1-Real.exp (-q*t))*g t))) := by
  dsimp only
  let g := fun t : ℝ => (L.ν (Iio (-t))).toReal
  have hg : Measurable g :=
    ((show Antitone (fun t : ℝ => L.ν (Iio (-t))) from fun a b hab =>
      measure_mono (Iio_subset_Iio (neg_le_neg hab))).measurable).ennreal_toReal
  have hpos (t : ℝ) (_ : 0 < t) : 0 ≤ g t := ENNReal.toReal_nonneg
  have hInt : IntegrableOn (fun t => (1-Real.exp (-t))*g t) (Ioi 0) := by
    simpa [g] using (snLaplaceExponentIntegratedTail L hLarge 1 zero_lt_one).1
  have hZero := integratedTailKernelTendsToZero g hg hpos hInt
  let a := L.c + (∫ y in Iic (-1:ℝ),y ∂L.ν)
  have hlim : Tendsto (fun q : ℝ => L.ψ q/q) (nhdsWithin 0 (Ioi 0)) (nhds a) := by
    have hc : Tendsto (fun q : ℝ => a+L.σ^2*q/2) (nhdsWithin 0 (Ioi 0)) (nhds a) := by
      have hc' : Continuous (fun q : ℝ => a+L.σ^2*q/2) := by fun_prop
      have ht : Tendsto (fun q : ℝ => a+L.σ^2*q/2)
          (nhdsWithin 0 (Ioi 0)) (nhds (a+L.σ^2*0/2)) := hc'.continuousAt.continuousWithinAt
      simpa using ht
    have ht := hc.add hZero
    simp only [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have he := (snLaplaceExponentIntegratedTail L hLarge q hq).2
    dsimp only [g,a]
    linarith
  have hmgf := finiteMeanRightMGFSlope P (L.X 1) hMean.1
    (by simpa using (L.laplace 1 1 zero_le_one).1)
  rw [hMean.2.1] at hmgf
  have heq (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, Real.exp (q*L.X 1 w) ∂P) = Real.exp (L.ψ q) := by
    simpa [SpectrallyNegativeLevy.ψ] using (L.laplace 1 q hq).2
  have hp0 : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hmu := (convexLaplaceExponentInfimumSlope L.ψ
    (fun q => ∫ w, Real.exp (q*L.X 1 w) ∂P) mu hp0 heq
    (levy_laplace_exponent_convexOn_nonnegative L) hmgf).1
  have ha : a = mu := tendsto_nhds_unique hlim hmu
  refine ⟨ha,fun q hq => ?_⟩
  have he := (snLaplaceExponentIntegratedTail L hLarge q hq).2
  have hEq : L.ψ q/q = mu+L.σ^2*q/2+(∫ t in Ioi 0,(1-Real.exp (-q*t))*g t) := by
    dsimp [a] at ha
    dsimp only [g]
    linarith
  refine ⟨hEq,?_⟩
  obtain ⟨_,hposq,hlimq⟩ := snPositiveMeanInfimumLimit P F L mu hMean
  have ht := hlimq q hq
  change Tendsto _ atTop (nhds (mu/(mu+L.σ^2*q/2+∫ t in Ioi 0,(1-Real.exp (-q*t))*g t)))
  rw [← hEq]
  have h : mu*q/L.ψ q = mu/(L.ψ q/q) := by rw [div_div_eq_mul_div]
  rwa [← h]

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.jointCharRootLaplaceFourierPowerV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:37:19.794578+00:00
-- url     : https://prove2.me/submissions/4465cca2-b6b2-4949-84d2-b6a4515875c0

import Theorems.hex_7c.hex_f2.Thm_Kyprianou_Ch06_Bridges_bivariateCharacteristicIntegralDeterminesMeasureV1
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- A joint characteristic convolution root also gives the corresponding
Laplace-Fourier power identity, by identifying the finite iid sum law. -/
theorem solution (mu nu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (n : Nat)
    (hroot : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu)^n)
    (a b : Complex) :
    (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂mu) =
    (∫ z, Complex.exp (a*(↑(z.1 : Real) : Complex)+b*(z.2 : Complex)) ∂nu)^n := by
  let S (x : Fin n → NNReal × Real) : NNReal × Real :=
    (∑ i, (x i).1, ∑ i, (x i).2)
  let Q := Measure.pi (fun _ : Fin n => nu)
  have hS : Measurable S :=
    (Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum _ fun i _ => measurable_snd.comp (measurable_pi_apply i))
  haveI : IsProbabilityMeasure (Q.map S) := Measure.isProbabilityMeasure_map hS.aemeasurable
  let L (c d : Complex) (z : NNReal × Real) :=
    Complex.exp (c*(↑(z.1 : Real) : Complex)+d*(z.2 : Complex))
  have hL (c d : Complex) : Measurable (L c d) := by fun_prop
  have hpow (c d : Complex) :
      (∫ z, L c d z ∂Q.map S) = (∫ z, L c d z ∂nu)^n := by
    rw [integral_map hS.aemeasurable (hL c d).aestronglyMeasurable]
    have hfun : (fun x : Fin n → NNReal × Real => L c d (S x)) =
        fun x => ∏ i, L c d (x i) := by
      funext x
      dsimp [L,S]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    rw [hfun]
    simpa [Q] using (integral_fintype_prod_eq_pow (μ := nu) (f := L c d) (ι := Fin n))
  have hmu : mu = Q.map S := by
    apply Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
    intro v t
    have hEq : (fun z : NNReal × Real =>
        Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))) =
        L (Complex.I*(v : Complex)) (Complex.I*(t : Complex)) := by
      funext z
      dsimp [L]
      congr 1
      push_cast
      ring
    rw [hEq,hpow]
    simpa only [hEq] using hroot v t
  rw [hmu]
  exact hpow a b

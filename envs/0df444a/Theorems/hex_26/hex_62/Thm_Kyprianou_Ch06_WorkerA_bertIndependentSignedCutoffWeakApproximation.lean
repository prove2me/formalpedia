-- Prove2me | Theorems.hex_26.hex_62.Thm_Kyprianou_Ch06_WorkerA_bertIndependentSignedCutoffWeakApproximation
-- name    : Kyprianou.Ch06.WorkerA.bertIndependentSignedCutoffWeakApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:43:59.030244+00:00
-- url     : https://prove2.me/theorems/2662f36b-1ad6-5390-b079-aa59ab8e9195
-- title:
--   Independent signed cutoffs give the uncompensated weak approximation
-- statement:
--   The finite compound Poisson laws obtained by independently truncating positive and reflected negative jumps at positive thresholds tending to zero converge to the original uncompensated Lévy marginal.
-- source:
--   Maller (2018), specialised finite compound Poisson approximations.

import Theorems.hex_27.hex_26.Thm_Kyprianou_Ch06_WorkerA_bertUncompensatedFiniteRegionWeakLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertIndependentSignedCutoffWeakApproximation (nu : Measure Real) (t : NNReal)
    (hzero : nu {0} = 0)
    (hfin : ∀ x > 0, nu (Ici x) < ⊤ ∧ nu (Iic (-x)) < ⊤)
    (e d : Nat → Real) (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (he0 : Tendsto e atTop (𝓝 0)) (hd0 : Tendsto d atTop (𝓝 0))
    (M : ProbabilityMeasure Real)
    (hint : ∀ q : Real, Integrable
      (fun x : Real => Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) nu)
    (hchar : ∀ q : Real, charFun (M : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu)) :
    ∃ Q : Nat → ProbabilityMeasure Real,
      (∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
        (((t : ENNReal) • nu.restrict (Ioi (0 : Real))).restrict (Ici (e n)) +
        ((((t : ENNReal) • (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)).restrict (Ici (d n))).map (fun x : Real => -x)))) ∧
      Tendsto Q atTop (𝓝 M) := by
  sorry

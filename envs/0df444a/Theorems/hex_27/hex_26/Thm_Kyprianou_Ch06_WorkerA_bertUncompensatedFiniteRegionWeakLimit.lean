-- Prove2me | Theorems.hex_27.hex_26.Thm_Kyprianou_Ch06_WorkerA_bertUncompensatedFiniteRegionWeakLimit
-- name    : Kyprianou.Ch06.WorkerA.bertUncompensatedFiniteRegionWeakLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:32:07.44965+00:00
-- url     : https://prove2.me/theorems/27265a86-ab0e-5ae9-9941-d9991d9bbf1e
-- title:
--   Uncompensated finite-region compound Poisson weak convergence
-- statement:
--   The compound Poisson laws of finite restrictions of an uncompensated integrable jump measure converge weakly to the Lévy marginal whose characteristic exponent is the full uncompensated jump integral, if the restrictions eventually contain almost every mark.
-- source:
--   Maller (2018), finite compound Poisson approximation, and Lévy continuity theorem.

import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertUncompensatedFiniteRegionWeakLimit (nu : Measure Real) (t : NNReal)
    (B : Nat → Set Real) (hB : ∀ n, MeasurableSet (B n))
    (hfin : ∀ n, nu (B n) < ⊤)
    (hcover : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∈ B n)
    (mu : ProbabilityMeasure Real)
    (hint : ∀ q : Real, Integrable
      (fun x : Real => Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) nu)
    (hchar : ∀ q : Real, charFun (mu : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu)) :
    ∃ Q : Nat → ProbabilityMeasure Real,
      (∀ n, (Q n : Measure Real) =
        KSATSingleFlip.Connect.compoundPoisson ((t : ENNReal) • nu.restrict (B n))) ∧
      Tendsto Q atTop (𝓝 mu) := by
  sorry

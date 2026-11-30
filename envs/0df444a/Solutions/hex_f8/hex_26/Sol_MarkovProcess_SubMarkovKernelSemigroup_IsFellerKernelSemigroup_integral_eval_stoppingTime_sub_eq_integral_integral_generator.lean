-- Prove2me | solution 1 for MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup.integral_eval_stoppingTime_sub_eq_integral_integral_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T10:28:06.661137+00:00
-- url     : https://prove2.me/submissions/c24c5b2d-47dd-48d1-9599-f05e3ea0fbe0

import Definitions.hex_36.hex_99.Def_MarkovProcess_V3H_Path_ExitTime_92962b9e
import Definitions.hex_4c.hex_6d.Def_MarkovProcess_V3H_Path_OptionalStopping_4dea182f
import Definitions.hex_ca.hex_d9.Def_MarkovProcess_V3H_Trajectory_DiscountedDynkin_a0eb8ff0
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import Theorems.hex_06.hex_9d.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsFellerKernelSemigroup_integrable_integral_generator_stoppingTime
import Theorems.hex_0c.hex_cf.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsFellerKernelSemigroup_integral_discountedDynkinProcess_stoppingTime

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The Dynkin martingale

For the continuous-path process `Q = continuousProcess P hP` of a conservative Feller semigroup
`P` and a function `f` in the generator domain of the `C₀` semigroup of `P`, with generator
`L f`, the **Dynkin process**

  `M t omega = f (omega t) - ∫₀ᵗ (L f) (omega s) ds`

is a martingale for the canonical filtration under `Q x`, for every starting point `x`
(`IsFellerKernelSemigroup.martingale_dynkinProcess`).

The route is the deterministic-time Dynkin identity
(`integral_eval_sub_eq_integral_integral_generator`), which says exactly that
`E_y M u = f y` for every time `u` and starting point `y` (`integral_dynkinProcess`), together
with the additive decomposition

  `M t omega = M s omega - f (omega s) + M (t - s) (shift s omega)`   (`s ≤ t`)

(`dynkinProcess_eq_add_shift`) and the simple Markov property in conditional-expectation form
(`continuousProcess_condExp_shift`): conditionally on the canonical filtration at time `s`, the
expectation of the last term is `f (omega s)`, which cancels the middle term.

The auxiliary facts proved on the way are of independent use: the Dynkin process is bounded by
`‖f‖ + t ‖L f‖` on `[0, t]` (`norm_dynkinProcess_le`), it is adapted to the canonical filtration
(`adapted_dynkinProcess`), and it is continuous in time along every path
(`continuous_dynkinProcess`).  Adaptedness of the time-integral term comes from progressive
measurability of the coordinate process together with measurability of Bochner integrals in a
parameter.

The exponentially discounted extension is developed in `Trajectory/DiscountedDynkin.lean`;
its zero-discount process is identified with this one by `discountedDynkinProcess_zero`.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ZeroAtInfty

namespace MarkovProcess.SubMarkovKernelSemigroup

noncomputable section

section C0Bound

variable {alpha : Type*} [TopologicalSpace alpha]



end C0Bound

variable {alpha : Type*} [MetricSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [LocallyCompactSpace alpha]

variable {P : SubMarkovKernelSemigroup alpha}

section Definition



/-- The Dynkin process, written out. -/
theorem IsFellerKernelSemigroup.dynkinProcess_apply (hFeller : P.IsFellerKernelSemigroup)
    (f : hFeller.c0Semigroup.generatorDomain) (t : NNReal) (omega : ContinuousPath alpha) :
    hFeller.dynkinProcess f t omega =
      (f : C₀(alpha, ℝ)) (omega t) -
        ∫ s in (0 : ℝ)..t, (hFeller.c0Semigroup.generator f) (omega (Real.toNNReal s)) :=
  rfl







end Definition

section Adapted

variable [SecondCountableTopology alpha]













end Adapted

section Decomposition



end Decomposition

section Process

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]
variable (hP : P.IsConservative)

section Expectation





end Expectation

section Martingale



end Martingale

end Process

end

end MarkovProcess.SubMarkovKernelSemigroup


/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The discounted Dynkin formula

For the continuous-path process of a conservative Feller semigroup, this file proves that the
Dynkin process with exponential discount is a martingale and applies optional stopping at an exit
time truncated by a deterministic horizon.  At zero discount it agrees with the Dynkin process
of `Trajectory/DynkinMartingale.lean`.

Main results: `IsFellerKernelSemigroup.discountedDynkinProcess`,
`discountedDynkinProcess_apply`, `discountedDynkinProcess_zero`,
`norm_discountedDynkinProcess_le`, `continuous_discountedDynkinProcess`,
`stronglyMeasurable_integral_discountedGenerator`,
`stronglyMeasurable_discountedDynkinProcess_canonicalFiltration`,
`stronglyMeasurable_discountedDynkinProcess`, `adapted_discountedDynkinProcess`,
`integrable_discountedDynkinProcess`, `integral_discountedDynkinProcess`,
`discountedDynkinProcess_eq_add_shift`, `martingale_discountedDynkinProcess`,
`progMeasurable_discountedDynkinProcess`, `measurable_discountedDynkinProcess_stoppingTime`,
`integral_discountedDynkinProcess_stoppingTime`, and
`integral_exp_eval_exitTimeTrunc_sub_eq_integral_integral`.

No assertion is made at an unbounded stopping time or about passage to an infinite horizon.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ZeroAtInfty

namespace MarkovProcess.SubMarkovKernelSemigroup

noncomputable section

variable {alpha : Type*} [MetricSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [LocallyCompactSpace alpha]

variable {P : SubMarkovKernelSemigroup alpha}

section ProcessDefinition



/-- The discounted Dynkin process, unfolded. -/
theorem IsFellerKernelSemigroup.discountedDynkinProcess_apply
    (hFeller : P.IsFellerKernelSemigroup) (f : hFeller.c0Semigroup.generatorDomain)
    (lam : ℝ) (t : NNReal) (omega : ContinuousPath alpha) :
    hFeller.discountedDynkinProcess f lam t omega =
      Real.exp (-lam * (t : ℝ)) * (f : C₀(alpha, ℝ)) (omega t) -
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) *
          (hFeller.c0Semigroup.generator f - lam • (f : C₀(alpha, ℝ)))
            (omega (Real.toNNReal s)) :=
  rfl

/-- At zero discount, the discounted Dynkin process is the ordinary Dynkin process. -/
theorem IsFellerKernelSemigroup.discountedDynkinProcess_zero
    (hFeller : P.IsFellerKernelSemigroup) (f : hFeller.c0Semigroup.generatorDomain) :
    hFeller.discountedDynkinProcess f 0 = hFeller.dynkinProcess f := by
  funext t omega
  simp only [IsFellerKernelSemigroup.discountedDynkinProcess_apply,
    IsFellerKernelSemigroup.dynkinProcess_apply, zero_mul, neg_zero, Real.exp_zero, one_mul,
    zero_smul, sub_zero]







end ProcessDefinition

section Adapted

variable [SecondCountableTopology alpha]











end Adapted

section Expectation

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]
variable (hP : P.IsConservative)





end Expectation

section Decomposition



end Decomposition

section Martingale

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]
variable (hP : P.IsConservative)



end Martingale

section OptionalStopping

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]
variable (hP : P.IsConservative)









end OptionalStopping

end

end MarkovProcess.SubMarkovKernelSemigroup


/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Dynkin's formula at a bounded stopping time, and the expected exit time

The Dynkin process of `f` in the generator domain is a martingale for the canonical filtration
under the continuous-path process `Q = continuousProcess P hP` (`martingale_dynkinProcess`), it is
bounded on bounded time intervals, and it is continuous in time along every path.  Optional
stopping (`MarkovProcess.integral_stoppedValue_eq_of_locallyBounded`) therefore applies at every
finite stopping time `T` bounded by a deterministic horizon, and gives **Dynkin's formula at a
bounded stopping time**:

  `E_x f(omega (T omega)) - f x = E_x ∫₀^{T omega} (L f)(omega s) ds`

(`integral_eval_stoppingTime_sub_eq_integral_integral_generator`, with the equivalent compact form
`integral_dynkinProcess_stoppingTime`).

The classical consequence is the **expected exit time bound**: if `L f ≤ -1` on an open set `U`
and `f` is bounded below by `m`, then the exit time from `U`, truncated at any horizon `K`, has
expectation at most `f x - m` from every starting point `x`
(`integral_exitTimeTrunc_le`).  The proof uses that strictly before the exit time the path is
still inside `U`, so the integrand of Dynkin's formula is at most `-1` there.

The truncation at `K` is what keeps the stopping time finite; the bound is uniform in `K`, and
`Trajectory/ExpectedExitTime.lean` removes the truncation by monotone convergence
(`lintegral_exitTime_le`, `ae_exitTime_lt_top`).

The progressive-measurability and optional-stopping statements below are the zero-discount
specializations of the corresponding results in `Trajectory/DiscountedDynkin.lean`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ZeroAtInfty

namespace MarkovProcess.SubMarkovKernelSemigroup

noncomputable section

variable {alpha : Type*} [MetricSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [LocallyCompactSpace alpha]

variable {P : SubMarkovKernelSemigroup alpha}

section ProgressiveMeasurability

variable [SecondCountableTopology alpha]





end ProgressiveMeasurability

section Stopping

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (hP : P.IsConservative)

/-- **Dynkin's formula at a bounded finite stopping time, in compact form**: the expectation of
the Dynkin process at a finite stopping time bounded by a deterministic horizon is the initial
value `f x`.  This is optional stopping applied to the Dynkin martingale. -/
theorem IsFellerKernelSemigroup.integral_dynkinProcess_stoppingTime
    (hFeller : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (f : hFeller.c0Semigroup.generatorDomain) (T : ContinuousPath alpha → NNReal)
    (hT : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := alpha))
      (fun omega ↦ (T omega : WithTop NNReal)))
    {K : NNReal} (hTK : ∀ omega, T omega ≤ K) (x : alpha) :
    ∫ omega, hFeller.dynkinProcess f (T omega) omega
        ∂(IsConservative.continuousProcess P hP x) =
      (f : C₀(alpha, ℝ)) x := by
  simpa only [hFeller.discountedDynkinProcess_zero f] using
    hFeller.integral_discountedDynkinProcess_stoppingTime hP hK f 0 T hT hTK x

/-- The position at a finite stopping time is integrable: it is Borel measurable and bounded by
the `C₀` norm of `f`. -/
theorem IsFellerKernelSemigroup.integrable_eval_stoppingTime
    (hFeller : P.IsFellerKernelSemigroup) (f : hFeller.c0Semigroup.generatorDomain)
    (T : ContinuousPath alpha → NNReal)
    (hT : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := alpha))
      (fun omega ↦ (T omega : WithTop NNReal))) (x : alpha) :
    Integrable (fun omega : ContinuousPath alpha ↦ (f : C₀(alpha, ℝ)) (omega (T omega)))
      (IsConservative.continuousProcess P hP x) := by
  refine Integrable.of_bound
    (((f : C₀(alpha, ℝ)).continuous.measurable.comp
      (ContinuousPath.measurable_eval_stoppingTime_borel T hT)).aestronglyMeasurable)
    ‖(f : C₀(alpha, ℝ))‖ (Eventually.of_forall fun omega ↦ ?_)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm (f : C₀(alpha, ℝ)).toBCF _





end Stopping

section ExitTime

variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (hP : P.IsConservative)









end ExitTime

end

end MarkovProcess.SubMarkovKernelSemigroup


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Dynkin's formula at a bounded stopping time, and the expected exit time

The Dynkin process of `f` in the generator domain is a martingale for the canonical filtration
under the continuous-path process `Q = continuousProcess P hP` (`martingale_dynkinProcess`), it is
bounded on bounded time intervals, and it is continuous in time along every path.  Optional
stopping (`MarkovProcess.integral_stoppedValue_eq_of_locallyBounded`) therefore applies at every
finite stopping time `T` bounded by a deterministic horizon, and gives **Dynkin's formula at a
bounded stopping time**:

  `E_x f(omega (T omega)) - f x = E_x ∫₀^{T omega} (L f)(omega s) ds`

(`integral_eval_stoppingTime_sub_eq_integral_integral_generator`, with the equivalent compact form
`integral_dynkinProcess_stoppingTime`).

The classical consequence is the **expected exit time bound**: if `L f ≤ -1` on an open set `U`
and `f` is bounded below by `m`, then the exit time from `U`, truncated at any horizon `K`, has
expectation at most `f x - m` from every starting point `x`
(`integral_exitTimeTrunc_le`).  The proof uses that strictly before the exit time the path is
still inside `U`, so the integrand of Dynkin's formula is at most `-1` there.

The truncation at `K` is what keeps the stopping time finite; the bound is uniform in `K`, and
`Trajectory/ExpectedExitTime.lean` removes the truncation by monotone convergence
(`lintegral_exitTime_le`, `ae_exitTime_lt_top`).

The progressive-measurability and optional-stopping statements below are the zero-discount
specializations of the corresponding results in `Trajectory/DiscountedDynkin.lean`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ZeroAtInfty



variable {alpha : Type*} [MetricSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [LocallyCompactSpace alpha]

variable {P : SubMarkovKernelSemigroup alpha}



variable [CompleteSpace alpha] [SecondCountableTopology alpha] [Nonempty alpha]

variable (hP : P.IsConservative)







namespace MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup

end MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup
open MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup
theorem solution
    (hFeller : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (f : hFeller.c0Semigroup.generatorDomain) (T : ContinuousPath alpha → NNReal)
    (hT : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := alpha))
      (fun omega ↦ (T omega : WithTop NNReal)))
    {K : NNReal} (hTK : ∀ omega, T omega ≤ K) (x : alpha) :
    ∫ omega, (f : C₀(alpha, ℝ)) (omega (T omega))
          ∂(IsConservative.continuousProcess P hP x) - (f : C₀(alpha, ℝ)) x =
      ∫ omega, (∫ s in (0 : ℝ)..(T omega : ℝ),
          (hFeller.c0Semigroup.generator f) (omega (Real.toNNReal s)))
        ∂(IsConservative.continuousProcess P hP x) := by
  have hstop := hFeller.integral_dynkinProcess_stoppingTime hP hK f T hT hTK x
  have hsplit : ∫ omega, hFeller.dynkinProcess f (T omega) omega
        ∂(IsConservative.continuousProcess P hP x) =
      (∫ omega, (f : C₀(alpha, ℝ)) (omega (T omega))
          ∂(IsConservative.continuousProcess P hP x)) -
        ∫ omega, (∫ s in (0 : ℝ)..(T omega : ℝ),
            (hFeller.c0Semigroup.generator f) (omega (Real.toNNReal s)))
          ∂(IsConservative.continuousProcess P hP x) := by
    simp only [IsFellerKernelSemigroup.dynkinProcess_apply]
    exact integral_sub (hFeller.integrable_eval_stoppingTime hP f T hT x)
      (hFeller.integrable_integral_generator_stoppingTime hP f T hT hTK x)
  linarith only [hstop, hsplit]

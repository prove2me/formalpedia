-- Prove2me | solution 1 for MarkovProcess.SubMarkovKernelSemigroup.IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_of_lintegral_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T13:00:19.093904+00:00
-- url     : https://prove2.me/submissions/ae313c6b-7de7-49d1-8fea-725fb3a477ee

import Definitions.hex_71.hex_7f.Def_MarkovProcess_V3H_Killed_Kernel_adff808d
import Definitions.hex_94.hex_13.Def_MarkovProcess_V3H_Trajectory_ExitTimeExponentialMoment_0f3c9ff2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Normed.Operator.Basic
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
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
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
import Theorems.hex_2d.hex_e0.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsConservative_lintegral_exponentialStoppingWeight_exitTime_le

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# A positive exponential moment for the exit time

A uniform bound on the survival probability at one horizon `t0` propagates to the multiples of
that horizon by the Chapman--Kolmogorov law for the killed kernels: if the process started
anywhere survives the horizon `t0` inside the open set `U` with probability at most `q`, then it
survives `k` horizons with probability at most `q ^ k`
(`IsConservative.measure_lt_exitTime_nsmul_le`).  Summing the resulting geometric layers bounds a
*positive* exponential moment of the exit time
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le`), for every rate `lam` with
`q * exp (lam * t0) < 1`.

The positive exponential weight is `ContinuousPath.exponentialStoppingWeight`, which takes the
value `⊤` where the time is infinite.  That branch is forced: reading the extended time through
`ENNReal.toReal` would return `1` at `⊤` and silently discard the paths that never leave `U`.  A
finite integral of the weight therefore certifies almost-sure finiteness
(`ContinuousPath.ae_lt_top_of_lintegral_exponentialStoppingWeight_ne_top`), which the survival
bound supplies on its own
(`IsConservative.ae_exitTime_lt_top_of_measure_lt_exitTime_le`).

Two consequences are recorded.  An expected-exit-time bound `E_y τ_U ≤ M` valid from every
starting point supplies the survival hypothesis at the horizon `t0 = K M` with `q = K⁻¹` by
Markov's inequality, for every multiplier `K > 1`
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_of_lintegral_le_mul`; the
multiplier `K = 2` is
`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_of_lintegral_le`), and a large
multiplier normalizes the moment to `2` at a rate that is still positive
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_two_of_lintegral_le`).  The
elementary pointwise bound `t ^ p ≤ (p / (lam * e)) ^ p * exp (lam * t)` converts an
exponential moment into every polynomial moment
(`IsConservative.lintegral_exitTime_pow_le`).

Every statement is an inequality of `ℝ≥0∞`-valued integrals; no integrability side condition and
no real-valued restatement appears.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MarkovProcess

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]













end ContinuousPath

namespace SubMarkovKernelSemigroup

noncomputable section

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [Nonempty alpha] [LocallyCompactSpace alpha]

variable (P : SubMarkovKernelSemigroup alpha) (hP : P.IsConservative)



















end

end SubMarkovKernelSemigroup

end MarkovProcess


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# A positive exponential moment for the exit time

A uniform bound on the survival probability at one horizon `t0` propagates to the multiples of
that horizon by the Chapman--Kolmogorov law for the killed kernels: if the process started
anywhere survives the horizon `t0` inside the open set `U` with probability at most `q`, then it
survives `k` horizons with probability at most `q ^ k`
(`IsConservative.measure_lt_exitTime_nsmul_le`).  Summing the resulting geometric layers bounds a
*positive* exponential moment of the exit time
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le`), for every rate `lam` with
`q * exp (lam * t0) < 1`.

The positive exponential weight is `ContinuousPath.exponentialStoppingWeight`, which takes the
value `⊤` where the time is infinite.  That branch is forced: reading the extended time through
`ENNReal.toReal` would return `1` at `⊤` and silently discard the paths that never leave `U`.  A
finite integral of the weight therefore certifies almost-sure finiteness
(`ContinuousPath.ae_lt_top_of_lintegral_exponentialStoppingWeight_ne_top`), which the survival
bound supplies on its own
(`IsConservative.ae_exitTime_lt_top_of_measure_lt_exitTime_le`).

Two consequences are recorded.  An expected-exit-time bound `E_y τ_U ≤ M` valid from every
starting point supplies the survival hypothesis at the horizon `t0 = K M` with `q = K⁻¹` by
Markov's inequality, for every multiplier `K > 1`
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_of_lintegral_le_mul`; the
multiplier `K = 2` is
`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_of_lintegral_le`), and a large
multiplier normalizes the moment to `2` at a rate that is still positive
(`IsConservative.lintegral_exponentialStoppingWeight_exitTime_le_two_of_lintegral_le`).  The
elementary pointwise bound `t ^ p ≤ (p / (lam * e)) ^ p * exp (lam * t)` converts an
exponential moment into every polynomial moment
(`IsConservative.lintegral_exitTime_pow_le`).

Every statement is an inequality of `ℝ≥0∞`-valued integrals; no integrability side condition and
no real-valued restatement appears.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal





variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [Nonempty alpha] [LocallyCompactSpace alpha]

variable (P : SubMarkovKernelSemigroup alpha) (hP : P.IsConservative)









namespace MarkovProcess.SubMarkovKernelSemigroup.IsConservative

end MarkovProcess.SubMarkovKernelSemigroup.IsConservative
open MarkovProcess.SubMarkovKernelSemigroup.IsConservative
theorem solution
    (hFeller : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (U : Set alpha) (hU : IsOpen U) (M : NNReal)
    (hM : ∀ y, ∫⁻ omega, ContinuousPath.exitTime U omega
      ∂(IsConservative.continuousProcess P hP y) ≤ (M : ℝ≥0∞))
    (K : ℝ≥0) (hK1 : 1 < K) (lam : ℝ) (hlam : 0 ≤ lam)
    (hrate : Real.exp (lam * ((K : ℝ) * (M : ℝ))) < (K : ℝ)) (x : alpha) :
    ∫⁻ omega, ContinuousPath.exponentialStoppingWeight lam (ContinuousPath.exitTime U) omega
        ∂(IsConservative.continuousProcess P hP x)
      ≤ ENNReal.ofReal (Real.exp (lam * ((K : ℝ) * (M : ℝ)))) *
        (1 - (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (lam * ((K : ℝ) * (M : ℝ)))))⁻¹ := by
  have hKpos : (0 : ℝ≥0) < K := lt_trans zero_lt_one hK1
  have hK0 : ((K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa only [ne_eq, ENNReal.coe_eq_zero] using hKpos.ne'
  have hcast : (((K * M : NNReal) : ℝ)) = (K : ℝ) * (M : ℝ) := by push_cast; ring
  have hExit : Measurable fun omega : ContinuousPath alpha ↦ ContinuousPath.exitTime U omega :=
    ContinuousPath.measurable_exitTime U hU
  have hq : ∀ y, IsConservative.continuousProcess P hP y
      {omega | ((K * M : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U omega} ≤ (K : ℝ≥0∞)⁻¹ := by
    intro y
    rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ M) with hM0 | hM0
    · have hzero : ∫⁻ omega, ContinuousPath.exitTime U omega
          ∂(IsConservative.continuousProcess P hP y) = 0 := by
        refine le_antisymm ?_ zero_le
        simpa only [← hM0, ENNReal.coe_zero] using! hM y
      have hae : ∀ᵐ omega ∂(IsConservative.continuousProcess P hP y),
          ContinuousPath.exitTime U omega = 0 := (lintegral_eq_zero_iff hExit).mp hzero
      have hnull : IsConservative.continuousProcess P hP y
          {omega | ((K * M : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U omega} = 0 :=
        measure_mono_null (fun omega homega ↦ (zero_le.trans_lt homega).ne') (ae_iff.mp hae)
      rw [hnull]
      exact zero_le
    · have hpos : ((K * M : NNReal) : ℝ≥0∞) ≠ 0 := by
        simp only [ne_eq, ENNReal.coe_eq_zero, mul_eq_zero, not_or]
        exact ⟨hKpos.ne', hM0.ne'⟩
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := IsConservative.continuousProcess P hP y)
        hExit.aemeasurable ((K * M : NNReal) : ℝ≥0∞)
      have hquot : ((K * M : NNReal) : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ = (M : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, mul_comm ((K : ℝ≥0∞)) ((M : ℝ≥0∞)), mul_assoc,
          ENNReal.mul_inv_cancel hK0 ENNReal.coe_ne_top, mul_one]
      have hle : ((K * M : NNReal) : ℝ≥0∞) * IsConservative.continuousProcess P hP y
          {omega | ((K * M : NNReal) : ℝ≥0∞) ≤ ContinuousPath.exitTime U omega} ≤
            ((K * M : NNReal) : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ := by
        rw [hquot]
        exact hmarkov.trans (hM y)
      have hcancel := (ENNReal.mul_le_mul_iff_right hpos ENNReal.coe_ne_top).mp hle
      refine le_trans (measure_mono ?_) hcancel
      intro omega homega
      exact le_of_lt (Set.mem_ofPred_eq ▸ homega)
  have hcontr : (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (lam * ((K : ℝ) * (M : ℝ)))) < 1 := by
    have hlt : ENNReal.ofReal (Real.exp (lam * ((K : ℝ) * (M : ℝ)))) < (K : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hKpos)).mpr hrate
    calc
      (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (lam * ((K : ℝ) * (M : ℝ))))
          < (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞) :=
        ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
          (ENNReal.inv_ne_top.mpr hK0) hlt
      _ = 1 := ENNReal.inv_mul_cancel hK0 ENNReal.coe_ne_top
  have hmain := hP.lintegral_exponentialStoppingWeight_exitTime_le P hFeller hK U hU
    ((K : ℝ≥0∞)⁻¹) (K * M) lam hlam (by rwa [hcast]) hq x
  rwa [hcast] at hmain

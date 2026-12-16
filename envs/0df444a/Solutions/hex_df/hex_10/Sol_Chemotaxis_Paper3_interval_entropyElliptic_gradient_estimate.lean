-- Prove2me | solution 1 for Chemotaxis.Paper3.interval_entropyElliptic_gradient_estimate
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:39.07793+00:00
-- url     : https://prove2.me/submissions/fbec067c-cd43-4b9a-adc9-908d1be81b0f

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_69.hex_d2.Def_Chemotaxis_Paper3_IntervalDomainEntropyEllipticWeight
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma betaTilde_nonneg (beta : ℝ) :
    0 ≤ betaTilde beta := by
  unfold betaTilde
  exact positivePart_nonneg _
lemma betaTilde_eq_zero_of_beta_le_half {beta : ℝ}
    (hbeta : beta ≤ (1 / 2 : ℝ)) :
    betaTilde beta = 0 := by
  unfold betaTilde
  apply positivePart_eq_zero_of_nonpos
  exact le_trans (min_le_right _ _) (by linarith)
lemma betaTilde_eq_two_mul_sub_one_of_mem_Icc {beta : ℝ}
    (hbeta : beta ∈ Set.Icc (1 / 2 : ℝ) 1) :
    betaTilde beta = 2 * beta - 1 := by
  unfold betaTilde
  have hnonneg : 0 ≤ 2 * beta - 1 := by linarith [hbeta.1]
  have hle_one : 2 * beta - 1 ≤ 1 := by linarith [hbeta.2]
  rw [min_eq_right hle_one]
  exact positivePart_eq_self_of_nonneg hnonneg
lemma betaTilde_eq_one_of_one_le_beta {beta : ℝ}
    (hbeta : 1 ≤ beta) :
    betaTilde beta = 1 := by
  unfold betaTilde
  have hone_le : 1 ≤ 2 * beta - 1 := by linarith
  rw [min_eq_left hone_le]
  exact positivePart_eq_self_of_nonneg zero_le_one
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
noncomputable section
/-- The scalar lower bound behind the first strong-sensitivity threshold.
The three cases are `beta <= 1/2`, `1/2 <= beta <= 1`, and `1 <= beta`. -/
theorem entropyEllipticWeight_lower
    {beta vStar v : ℝ}
    (hbeta : 0 ≤ beta) (hvStar : 0 ≤ vStar) (hv : 0 ≤ v) :
    (1 + betaTilde beta * vStar) * (1 + v) ^ (-2 * beta) ≤
      entropyEllipticWeight beta vStar v := by
  have hbase : 1 ≤ 1 + v := by linarith
  have hbase_pos : 0 < 1 + v := lt_of_lt_of_le zero_lt_one hbase
  by_cases hhalf : beta ≤ 1 / 2
  · have heta : betaTilde beta = 0 :=
      betaTilde_eq_zero_of_beta_le_half hhalf
    rw [entropyEllipticWeight, heta]
    norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  by_cases hone : beta ≤ 1
  · have hmem : beta ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge hhalf, hone⟩
    have heta : betaTilde beta = 2 * beta - 1 :=
      betaTilde_eq_two_mul_sub_one_of_mem_Icc hmem
    rw [entropyEllipticWeight, heta]
    have hpow_split :
        (1 + v) ^ (-(2 * beta - 1)) =
          (1 + v) * (1 + v) ^ (-2 * beta) := by
      calc
        (1 + v) ^ (-(2 * beta - 1)) =
            (1 + v) ^ (1 + (-2 * beta)) := by
          congr 1
          ring
        _ = (1 + v) ^ (1 : ℝ) * (1 + v) ^ (-2 * beta) := by
          rw [Real.rpow_add hbase_pos]
        _ = (1 + v) * (1 + v) ^ (-2 * beta) := by
          rw [Real.rpow_one]
    have hpow_tail :
        (1 + v) ^ (-(2 * beta - 1) - 1) =
          (1 + v) ^ (-2 * beta) := by
      congr 1
      ring
    rw [hpow_split, hpow_tail]
    have hcoef :
        1 + (2 * beta - 1) * vStar ≤
          (1 + v) - (2 * beta - 1) * (v - vStar) := by
      have heta_nonneg : 0 ≤ 2 * beta - 1 := by linarith [hmem.1]
      have heta_le_one : 2 * beta - 1 ≤ 1 := by linarith [hmem.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr heta_le_one) hv]
    have hpow_nonneg : 0 ≤ (1 + v) ^ (-2 * beta) :=
      Real.rpow_nonneg hbase_pos.le _
    nlinarith [mul_le_mul_of_nonneg_right hcoef hpow_nonneg]
  · have hone_le : 1 ≤ beta := le_of_not_ge hone
    have heta : betaTilde beta = 1 :=
      betaTilde_eq_one_of_one_le_beta hone_le
    rw [entropyEllipticWeight, heta]
    norm_num
    have hpow_le :
        (1 + v) ^ (-(2 * beta)) ≤ ((1 + v) ^ (2 : ℕ))⁻¹ := by
      calc
        (1 + v) ^ (-(2 * beta)) ≤ (1 + v) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
        _ = ((1 + v) ^ (2 : ℕ))⁻¹ := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
            Real.rpow_neg hbase_pos.le, Real.rpow_two]
    have hpow_inv :
        (1 + v)⁻¹ - (v - vStar) * ((1 + v) ^ (2 : ℕ))⁻¹ =
          (1 + vStar) * ((1 + v) ^ (2 : ℕ))⁻¹ := by
      have hne : 1 + v ≠ 0 := ne_of_gt hbase_pos
      field_simp
      ring
    rw [Real.rpow_neg_one]
    calc
      (1 + vStar) * (1 + v) ^ (-(2 * beta)) ≤
          (1 + vStar) * ((1 + v) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)
      _ = (1 + v)⁻¹ - (v - vStar) * ((1 + v) ^ (2 : ℕ))⁻¹ :=
        hpow_inv.symm
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
namespace Chemotaxis.Paper3
noncomputable section
/-- Weighted scalar Young inequality with the exact coefficient used in the
elliptic multiplier estimate. -/
theorem entropyElliptic_source_young
    {mu nu H w weight : ℝ}
    (hmu : 0 < mu) (hweight : 0 ≤ weight) :
    nu * H * w * weight ≤
      mu * w ^ 2 * weight + nu ^ 2 / (4 * mu) * H ^ 2 * weight := by
  rw [← sub_nonneg]
  have hden : 0 ≤ 1 / (4 * mu) := by positivity
  have hsquare : 0 ≤ weight * (2 * mu * w - nu * H) ^ 2 :=
    mul_nonneg hweight (sq_nonneg _)
  have hprod : 0 ≤ 1 / (4 * mu) *
      (weight * (2 * mu * w - nu * H) ^ 2) :=
    mul_nonneg hden hsquare
  convert hprod using 1
  field_simp [ne_of_gt hmu]
  ring
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {mu nu beta gamma uStar vStar : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu)
    (hbeta : 0 ≤ beta) (_hgamma : 0 < gamma)
    (_huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {U V : ℝ → ℝ}
    (hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1))
    (hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x)
    (hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1))
    (hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1))
    (hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x)
    (hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = mu * V x - nu * U x ^ gamma)
    (hNeu0 : deriv V 0 = 0) (hNeu1 : deriv V 1 = 0)
    (heq : mu * vStar = nu * uStar ^ gamma) :
    (1 + betaTilde beta * vStar) *
        (∫ x in (0 : ℝ)..1,
          (deriv V x) ^ 2 * (1 + V x) ^ (-2 * beta)) ≤
      nu ^ 2 / (4 * mu) *
        (∫ x in (0 : ℝ)..1, (U x ^ gamma - uStar ^ gamma) ^ 2) := by
  let eta : ℝ := betaTilde beta
  let B : ℝ → ℝ := fun x => (1 + V x) ^ (-eta)
  let W : ℝ → ℝ := fun x => (V x - vStar) * B x
  let W' : ℝ → ℝ := fun x =>
    entropyEllipticWeight beta vStar (V x) * deriv V x
  let H : ℝ → ℝ := fun x => U x ^ gamma - uStar ^ gamma
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := hV2.continuousOn
  have hbase_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + V x := by
    intro x hx
    linarith [hVnonneg x hx]
  have hBcont : ContinuousOn B (Set.Icc (0 : ℝ) 1) := by
    dsimp [B]
    exact (continuousOn_const.add hVcont).rpow_const
      (fun x hx => Or.inl (ne_of_gt (hbase_pos x hx)))
  have htailcont : ContinuousOn
      (fun x => (1 + V x) ^ (-eta - 1)) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hVcont).rpow_const
      (fun x hx => Or.inl (ne_of_gt (hbase_pos x hx)))
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := by
    exact (hVcont.sub continuousOn_const).mul hBcont
  have hweightcont : ContinuousOn
      (fun x => entropyEllipticWeight beta vStar (V x))
      (Set.Icc (0 : ℝ) 1) := by
    unfold entropyEllipticWeight
    exact hBcont.sub
      (((continuousOn_const.mul (hVcont.sub continuousOn_const))).mul htailcont)
  have hW'cont : ContinuousOn W' (Set.Icc (0 : ℝ) 1) :=
    hweightcont.mul hdVcont
  have hWderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt W (W' x) x := by
    intro x hx
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hVderiv :=
      (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
        isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).1
    have hbaseDeriv : HasDerivAt (fun y => 1 + V y) (deriv V x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add hVderiv using 1 <;> (try rfl)
      ring
    have hpowDeriv := hbaseDeriv.rpow_const (p := -eta)
      (Or.inl (ne_of_gt (hbase_pos x hxIcc)))
    convert (hVderiv.sub_const vStar).mul hpowDeriv using 1 <;> (try rfl)
    dsimp [W, W', B, eta, entropyEllipticWeight]
    ring
  have hV2deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv V) (deriv (deriv V) x) x := by
    intro x hx
    exact (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).2
  have hW'int : IntervalIntegrable W' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hW'cont
  have hV2int : IntervalIntegrable (deriv (deriv V)) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hV2
  have hWV2int : IntervalIntegrable
      (fun x => W x * deriv (deriv V) x) volume 0 1 :=
    hV2int.continuousOn_mul (by
      simpa [Set.uIcc_of_le zero_le_one] using hWcont)
  have hW'dVint : IntervalIntegrable
      (fun x => W' x * deriv V x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hW'cont.mul hdVcont
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := W) (v := deriv V)
    (u' := W') (v' := deriv (deriv V))
    (by simpa [Set.uIcc_of_le zero_le_one] using hWcont)
    (by simpa [Set.uIcc_of_le zero_le_one] using hdVcont)
    (by simpa using hWderiv) (by simpa using hV2deriv) hW'int hV2int
  have hIBPzero :
      (∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x) =
        -∫ x in (0 : ℝ)..1, W' x * deriv V x := by
    rw [hNeu0, hNeu1] at hIBP
    linarith
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    dsimp [H]
    exact (hUcont.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).sub continuousOn_const
  have hQcont : ContinuousOn
      (fun x => (V x - vStar) ^ 2 * B x) (Set.Icc (0 : ℝ) 1) :=
    (hVcont.sub continuousOn_const).pow 2 |>.mul hBcont
  have hRcont : ContinuousOn
      (fun x => H x * (V x - vStar) * B x) (Set.Icc (0 : ℝ) 1) :=
    (hHcont.mul (hVcont.sub continuousOn_const)).mul hBcont
  have hQint : IntervalIntegrable
      (fun x => (V x - vStar) ^ 2 * B x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hQcont
  have hRint : IntervalIntegrable
      (fun x => H x * (V x - vStar) * B x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hRcont
  have hPDEint :
      (∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x) =
        mu * (∫ x in (0 : ℝ)..1, (V x - vStar) ^ 2 * B x) -
          nu * (∫ x in (0 : ℝ)..1, H x * (V x - vStar) * B x) := by
    calc
      _ = ∫ x in (0 : ℝ)..1,
          mu * ((V x - vStar) ^ 2 * B x) -
            nu * (H x * (V x - vStar) * B x) := by
        apply intervalIntegral.integral_congr_ae
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
          have hs : {x : ℝ | ¬ x ≠ 1} = ({1} : Set ℝ) := by
            ext x
            simp
          rw [MeasureTheory.ae_iff, hs]
          exact Real.volume_singleton
        filter_upwards [hne1] with x hxne hxmem
        rw [Set.uIoc_of_le zero_le_one] at hxmem
        have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxne⟩
        have hpde := hVxx x hx
        have hpde' : deriv (deriv V) x =
            mu * (V x - vStar) - nu * H x := by
          dsimp [H]
          linarith
        dsimp [W]
        rw [hpde']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hQint.const_mul mu)
            (hRint.const_mul nu),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hbalance :
      (∫ x in (0 : ℝ)..1, W' x * deriv V x) +
          mu * (∫ x in (0 : ℝ)..1, (V x - vStar) ^ 2 * B x) =
        nu * (∫ x in (0 : ℝ)..1, H x * (V x - vStar) * B x) := by
    linarith [hIBPzero, hPDEint]
  have hBnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ B x := by
    intro x hx
    exact Real.rpow_nonneg (hbase_pos x hx).le _
  have hH2Bcont : ContinuousOn (fun x => H x ^ 2 * B x)
      (Set.Icc (0 : ℝ) 1) := hHcont.pow 2 |>.mul hBcont
  have hH2Bint : IntervalIntegrable (fun x => H x ^ 2 * B x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hH2Bcont
  have hYoungInt :
      nu * (∫ x in (0 : ℝ)..1, H x * (V x - vStar) * B x) ≤
        mu * (∫ x in (0 : ℝ)..1, (V x - vStar) ^ 2 * B x) +
          nu ^ 2 / (4 * mu) *
            (∫ x in (0 : ℝ)..1, H x ^ 2 * B x) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hQint.const_mul mu)
      (hH2Bint.const_mul (nu ^ 2 / (4 * mu)))]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hRint.const_mul nu)
      ((hQint.const_mul mu).add
        (hH2Bint.const_mul (nu ^ 2 / (4 * mu))))
      (fun x hx => by
        simpa [mul_assoc] using
          entropyElliptic_source_young (mu := mu) (nu := nu)
            (H := H x) (w := V x - vStar) (weight := B x)
            hmu (hBnonneg x hx))
  have hAupper :
      (∫ x in (0 : ℝ)..1, W' x * deriv V x) ≤
        nu ^ 2 / (4 * mu) *
          (∫ x in (0 : ℝ)..1, H x ^ 2 * B x) := by
    linarith [hbalance, hYoungInt]
  have hB_le_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, B x ≤ 1 := by
    intro x hx
    dsimp [B, eta]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [hVnonneg x hx]) (neg_nonpos.mpr (betaTilde_nonneg beta))
  have hH2int : IntervalIntegrable (fun x => H x ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hHcont.pow 2; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hsourceUpper :
      (∫ x in (0 : ℝ)..1, H x ^ 2 * B x) ≤
        ∫ x in (0 : ℝ)..1, H x ^ 2 := by
    exact intervalIntegral.integral_mono_on (by norm_num) hH2Bint hH2int
      (fun x hx => by
        have hsquare := sq_nonneg (H x)
        nlinarith [mul_le_mul_of_nonneg_left (hB_le_one x hx) hsquare])
  have hcoef_nonneg : 0 ≤ nu ^ 2 / (4 * mu) := by positivity
  have hAupper' :
      (∫ x in (0 : ℝ)..1, W' x * deriv V x) ≤
        nu ^ 2 / (4 * mu) *
          (∫ x in (0 : ℝ)..1, H x ^ 2) :=
    hAupper.trans (mul_le_mul_of_nonneg_left hsourceUpper hcoef_nonneg)
  have hGradCont : ContinuousOn
      (fun x => (deriv V x) ^ 2 * (1 + V x) ^ (-2 * beta))
      (Set.Icc (0 : ℝ) 1) :=
    (hdVcont.pow 2).mul
      ((continuousOn_const.add hVcont).rpow_const
        (fun x hx => Or.inl (ne_of_gt (hbase_pos x hx))))
  have hGradInt : IntervalIntegrable
      (fun x => (deriv V x) ^ 2 * (1 + V x) ^ (-2 * beta))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hGradCont
  have hAlower :
      (1 + betaTilde beta * vStar) *
          (∫ x in (0 : ℝ)..1,
            (deriv V x) ^ 2 * (1 + V x) ^ (-2 * beta)) ≤
        ∫ x in (0 : ℝ)..1, W' x * deriv V x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hGradInt.const_mul (1 + betaTilde beta * vStar)) hW'dVint
      (fun x hx => by
        have hw := entropyEllipticWeight_lower hbeta hvStar (hVnonneg x hx)
        have hsquare : 0 ≤ (deriv V x) ^ 2 := sq_nonneg _
        dsimp [W']
        nlinarith [mul_le_mul_of_nonneg_right hw hsquare])
  simpa [H] using hAlower.trans hAupper'

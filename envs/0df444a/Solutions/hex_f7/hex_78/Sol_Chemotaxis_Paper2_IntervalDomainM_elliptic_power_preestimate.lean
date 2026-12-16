-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.elliptic_power_preestimate
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:42.788184+00:00
-- url     : https://prove2.me/submissions/052d3527-900d-4301-9fd0-88a3c68d564a

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem exists_uniform_u_lower_at_time
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∃ δ > 0, ∀ x : intervalDomain.Point, δ ≤ u t x := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have hcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using solution_lift_continuousOn_Icc hsol ⟨ht0, htT⟩
  obtain ⟨x0, hx0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  let δ := U x0
  have hδ : 0 < δ := by
    dsimp [δ]
    exact solution_lift_pos_Icc hsol ⟨ht0, htT⟩ x0 hx0
  refine ⟨δ, hδ, ?_⟩
  intro x
  have hx := hmin x.2
  change U x0 ≤ U x.1 at hx
  exact hx.trans_eq (intervalDomainLift_coe_apply (u t) x)
theorem classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t δ : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hδ : 0 < δ) (hu : ∀ x : intervalDomain.Point, δ ≤ u t x) :
    ∀ x : intervalDomain.Point, p.ν / p.μ * δ ^ p.γ ≤ v t x := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := hV2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv V) y := by
    intro y hy
    exact ((Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) y = p.μ * V y - p.ν * (U y) ^ p.γ := by
    intro y hy
    simpa [U, V] using v_xx_eq_reaction_lift hsol ht0 htT hy.1 hy.2
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * δ ^ p.γ ≤ p.ν * (U y) ^ p.γ := by
    intro y hy
    have hyu : δ ≤ U y := by
      simpa [U, intervalDomainLift, Set.Ioo_subset_Icc_self hy] using
        hu (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomain.Point)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le hyu p.hγ.le) p.hν.le
  have hneu := hsol.regularity.2.2.2.1 t ht
  have hlower := Chemotaxis.Paper3.interval_elliptic_lower_bound_of_source_ge
    (V := V) (Src := fun y => p.ν * (U y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * δ ^ p.γ)
    p.hμ hVcont hd2 hPDE hSrc hneu.2.1 hneu.2.2
  intro x
  have hx := hlower x.1 x.2
  have hconst : (p.ν * δ ^ p.γ) / p.μ = p.ν / p.μ * δ ^ p.γ := by ring
  rw [hconst] at hx
  exact hx.trans_eq (intervalDomainLift_coe_apply (v t) x)
theorem solution_lift_v_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (v t) x := by
  obtain ⟨δ, hδ, hu⟩ := exists_uniform_u_lower_at_time hsol ht0 htT
  have hv := classical_v_lower_of_u_lower_at_time hsol ht0 htT hδ hu
  have hc : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  intro x hx
  have h := hv (⟨x, hx⟩ : intervalDomain.Point)
  simpa [intervalDomainLift, hx] using hc.trans_le h
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q) :
    p.μ * (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ≤
      p.ν * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ *
          intervalDomainLift (v t) x ^ (q - 1)) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let W : ℝ → ℝ := fun x => V x ^ (q - 1)
  let W' : ℝ → ℝ := fun x => (q - 1) * V x ^ (q - 2) * deriv V x
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos_Icc hsol ht x hx
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) 1) :=
    hV2.continuousOn.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hW'cont : ContinuousOn W' (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul
      (hV2.continuousOn.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hVpos x hx))))).mul hdVcont
  have hWderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W (W' x) x := by
    intro x hx
    have hVderiv := (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).1
    convert hVderiv.rpow_const (p := q - 1)
      (Or.inl (ne_of_gt (hVpos x (Set.Ioo_subset_Icc_self hx)))) using 1; dsimp [W, W']; ring_nf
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
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := W) (v := deriv V)
    (u' := W') (v' := deriv (deriv V))
    (by simpa [Set.uIcc_of_le zero_le_one] using hWcont)
    (by simpa [Set.uIcc_of_le zero_le_one] using hdVcont)
    (by simpa using hWderiv) (by simpa using hV2deriv) hW'int hV2int
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hgradnn : 0 ≤ ∫ x in (0 : ℝ)..1, W' x * deriv V x := by
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => by
      have hq1 : 0 ≤ q - 1 := by linarith
      have hvpow : 0 ≤ V x ^ (q - 2) := Real.rpow_nonneg (hVpos x hx).le _
      dsimp [W']
      nlinarith [sq_nonneg (deriv V x), mul_nonneg hq1 hvpow])
  have hlapnonpos : ∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x ≤ 0 := by
    rw [hIBP, hNeu0, hNeu1]
    linarith
  have hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      W x * deriv (deriv V) x =
        p.μ * V x ^ q - p.ν * (U x ^ p.γ * V x ^ (q - 1)) := by
    intro x hx
    have hpde : deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
      simpa [V, U] using v_xx_eq_reaction_lift hsol ht0 htT hx.1 hx.2
    have hpow : V x ^ (q - 1) * V x = V x ^ q := by
      calc
        V x ^ (q - 1) * V x = V x ^ (q - 1) * V x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = V x ^ ((q - 1) + 1) := by
          rw [Real.rpow_add (hVpos x (Set.Ioo_subset_Icc_self hx))]
        _ = V x ^ q := by congr 1; ring
    dsimp [W]
    rw [hpde]
    rw [show V x ^ (q - 1) * (p.μ * V x - p.ν * U x ^ p.γ) =
      p.μ * (V x ^ (q - 1) * V x) -
        p.ν * (U x ^ p.γ * V x ^ (q - 1)) by ring, hpow]
  have hleftInt : IntervalIntegrable (fun x => W x * deriv (deriv V) x)
      volume 0 1 := hV2int.continuousOn_mul (by
        simpa [Set.uIcc_of_le zero_le_one] using hWcont)
  have hmuInt : IntervalIntegrable (fun x => p.μ * V x ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul
      (hV2.continuousOn.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hVpos x hx))))
  have hsrcInt : IntervalIntegrable
      (fun x => p.ν * (U x ^ p.γ * V x ^ (q - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul
      (((solution_lift_continuousOn_Icc hsol ht).rpow_const
          (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
        (hV2.continuousOn.rpow_const
          (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))))
  have heq :
      (∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x) =
        p.μ * (∫ x in (0 : ℝ)..1, V x ^ q) -
          p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ * V x ^ (q - 1)) := by
    calc
      _ = ∫ x in (0 : ℝ)..1,
          p.μ * V x ^ q - p.ν * (U x ^ p.γ * V x ^ (q - 1)) := by
        apply intervalIntegral.integral_congr_ae
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
          have heq : {x : ℝ | ¬ x ≠ 1} = ({1} : Set ℝ) := by ext x; simp
          rw [MeasureTheory.ae_iff, heq]
          exact Real.volume_singleton
        filter_upwards [hne1] with x hxne hxmem
        rw [Set.uIoc_of_le zero_le_one] at hxmem
        exact hVxx x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxne⟩
      _ = _ := by
        rw [intervalIntegral.integral_sub hmuInt hsrcInt,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  rw [heq] at hlapnonpos
  simpa [V, U] using (show
    p.μ * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
      p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ * V x ^ (q - 1)) by linarith)

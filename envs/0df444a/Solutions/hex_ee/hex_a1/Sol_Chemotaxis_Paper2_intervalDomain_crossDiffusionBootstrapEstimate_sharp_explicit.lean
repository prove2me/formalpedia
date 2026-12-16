-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:19:08.116484+00:00
-- url     : https://prove2.me/submissions/381fb862-d968-49df-9038-896079b27b95

import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
import Definitions.hex_f0.hex_f2.Def_Chemotaxis_Paper2_IntervalDomainSharpCrossDiffusionBootstrap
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
import Theorems.hex_b6.hex_8d.Thm_Chemotaxis_Paper2_intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms (contDiffOn_two_hasDerivAt_pair)
namespace Chemotaxis.Paper3
noncomputable section
 theorem lift_eq_interior_from_ce62e3b82b (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
theorem intervalDomain_classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hdelta : 0 < deltaU)
    (hu : ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hclosed := hreg.2.2.2.2.1 t ht
  obtain ⟨_hu_closed, hv_closed⟩ := hclosed
  obtain ⟨hv_c2, _hv_deriv0, _hv_deriv1⟩ := hv_closed
  have hneu := hreg.2.2.2.1 t ht
  obtain ⟨_hneu_u, hneu_v⟩ := hneu
  obtain ⟨hNeu0, hNeu1⟩ := hneu_v
  have hv_cont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    hv_c2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact
      ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
        (hv_c2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y
        = p.μ * intervalDomainLift (v t) y
          - p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht.1 ht.2 hxy
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (v t) hy, _root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
    have hlap : intervalDomain.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        = deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * deltaU ^ p.γ ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hyu : deltaU ≤ intervalDomainLift (u t) y := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
      exact hu ⟨y, Set.Ioo_subset_Icc_self hy⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le hyu p.hγ.le) p.hν.le
  have hlower := interval_elliptic_lower_bound_of_source_ge
    (V := intervalDomainLift (v t))
    (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * deltaU ^ p.γ)
    p.hμ hv_cont hd2 hPDE_v hSrc hNeu0 hNeu1
  intro x
  have hx := hlower x.1 x.2
  have hconst :
      (p.ν * deltaU ^ p.γ) / p.μ
        = p.ν / p.μ * deltaU ^ p.γ := by
    ring
  rw [hconst] at hx
  have hsimpa := hx
  simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢; exact hsimpa
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomain_leftEndpoint_mem_boundary :
    intervalDomainLeftEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainLeftEndpoint.1 = 0 ∨ intervalDomainLeftEndpoint.1 = 1
  left
  rfl
theorem intervalDomain_rightEndpoint_mem_boundary :
    intervalDomainRightEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainRightEndpoint.1 = 0 ∨ intervalDomainRightEndpoint.1 = 1
  right
  rfl
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Uniform positive lower bound for `lift (u τ)` on a closed time sub-interval
`[s,t] ⊂ (0,T)` jointly in time and space.**

For a positive classical solution and any `0 < s ≤ t < T`, there exists `δ > 0`
such that `δ ≤ intervalDomainLift (u τ) x` simultaneously for every `τ ∈ [s,t]`
and every `x ∈ [0,1]`.

Proof: conjunct (9) of the classical regularity bundle gives joint continuity of
`(τ,x) ↦ intervalDomainLift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`; the compact closed
slab `Icc s t ×ˢ Icc 0 1` sits inside that open-by-closed slab, so the function
attains its minimum on the compact at some `(τ₀,x₀)`; closed-domain positivity
`u_pos'` (via `solution_lift_pos`) makes that minimum strictly positive. -/
theorem lift_u_uniformPositive_on_compact
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ τ ∈ Set.Icc s t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ intervalDomainLift (u τ) x := by
  classical
  -- (9) joint continuity of `(τ,x) ↦ lift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`.
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.2.2).1
  -- compact slab `Icc s t ×ˢ Icc 0 1`.
  have hKcompact : IsCompact (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  -- inclusion `Icc s t ×ˢ Icc 0 1 ⊆ Ioo 0 T ×ˢ Icc 0 1`.
  have hsub : Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    refine ⟨⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 htT⟩, hx⟩
  -- restrict continuity to the compact slab.
  have hcontK : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) := hfield.mono hsub
  -- minimum of the (uncurried) continuous function on the nonempty compact.
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
    hKcompact.exists_isMinOn hKne hcontK
  -- the minimum value is positive: `q₀ = (τ₀, x₀)` with `τ₀ ∈ Ioo 0 T`,
  -- `x₀ ∈ Icc 0 1`, so `solution_lift_pos` applies.
  obtain ⟨τ₀, x₀⟩ := q₀
  obtain ⟨hτ₀_mem, hx₀_mem⟩ := hq₀_mem
  have hτ₀_open : τ₀ ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le hs hτ₀_mem.1, lt_of_le_of_lt hτ₀_mem.2 htT⟩
  have hmin_pos : 0 < intervalDomainLift (u τ₀) x₀ :=
    solution_lift_pos hsol hτ₀_open x₀ hx₀_mem
  refine ⟨intervalDomainLift (u τ₀) x₀, hmin_pos, ?_⟩
  intro τ hτ x hx
  have hmem : (τ, x) ∈ Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hτ, hx⟩
  exact isMinOn_iff.mp hq₀_min (τ, x) hmem
end
end Chemotaxis.Paper2
end

section
open MeasureTheory intervalIntegral Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
/-- Convert an interval-domain power integral to the raw lift integral. -/
theorem intervalDomain_integral_power_lift
    {f : intervalDomainPoint → ℝ} {a : ℝ} :
    intervalDomain.integral (fun x => f x ^ a) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a := by
  change intervalDomainIntegral (fun x => f x ^ a) =
    ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
/-- Convert the abstract weighted-gradient integral to the raw lift expression. -/
theorem intervalDomain_weightedGradient_integral_lift
    {f : intervalDomainPoint → ℝ} {pExp : ℝ} :
    intervalDomain.integral
        (fun x => f x ^ (pExp - 2) * (intervalDomain.gradNorm f x) ^ 2) =
      ∫ y in (0 : ℝ)..1,
        intervalDomainLift f y ^ (pExp - 2) *
          |deriv (intervalDomainLift f) y| ^ 2 := by
  change intervalDomainIntegral
      (fun x => f x ^ (pExp - 2) * (intervalDomainGradNorm f x) ^ 2) =
    ∫ y in (0 : ℝ)..1,
      intervalDomainLift f y ^ (pExp - 2) *
        |deriv (intervalDomainLift f) y| ^ 2
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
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
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem intervalDomain_solution_derivWithin_u_left_zero
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
  have hset : (Set.Ici (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun h0 => ⟨h0, le_of_lt hx⟩, fun h => h.1⟩
  have hN := (hsol.neumann ht0 htT intervalDomain_leftEndpoint_mem_boundary).1
  have hNeq :
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint =
        derivWithin (intervalDomainLift (u t)) (Set.Ici (0 : ℝ)) 0 := by
    change intervalDomainNormalDeriv (u t) intervalDomainLeftEndpoint = _
    unfold intervalDomainNormalDeriv
    rw [if_pos (show (intervalDomainLeftEndpoint : intervalDomainPoint).1 = 0
      from rfl)]
  rw [hNeq, derivWithin_congr_set hset] at hN
  exact hN
theorem intervalDomain_solution_derivWithin_u_right_zero
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
  have hset : (Set.Iic (1 : ℝ)) =ᶠ[𝓝 (1 : ℝ)] Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun h1 => ⟨le_of_lt hx, h1⟩, fun h => h.2⟩
  have hN := (hsol.neumann ht0 htT intervalDomain_rightEndpoint_mem_boundary).1
  have hNeq :
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint =
        derivWithin (intervalDomainLift (u t)) (Set.Iic (1 : ℝ)) 1 := by
    change intervalDomainNormalDeriv (u t) intervalDomainRightEndpoint = _
    unfold intervalDomainNormalDeriv
    rw [if_neg (show ¬ (intervalDomainRightEndpoint : intervalDomainPoint).1 = 0
        by norm_num [intervalDomainRightEndpoint]),
      if_pos (show (intervalDomainRightEndpoint : intervalDomainPoint).1 = 1
        from rfl)]
  rw [hNeq, derivWithin_congr_set hset] at hN
  exact hN
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem intervalDomain_solution_lift_v_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (v t) x := by
  obtain ⟨δ, hδ, hδu⟩ :=
    lift_u_uniformPositive_on_compact hsol ht0 (le_refl t) htT
  have hvlow := Chemotaxis.Paper3.intervalDomain_classical_v_lower_of_u_lower_at_time
      (p := p) (T := T) (t := t) (u := u) (v := v) hsol ⟨ht0, htT⟩ hδ
      (fun X => by
        have heq : intervalDomainLift (u t) X.1 = u t X := by
          by_cases hxmem : X.1 ∈ Set.Icc (0 : ℝ) 1
          · simp [intervalDomainLift, hxmem]
          · exact (hxmem X.2).elim
        rw [← heq]
        exact hδu t ⟨le_rfl, le_rfl⟩ X.1 X.2)
  intro x hx
  have hconst : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  have hxlow := hvlow (⟨x, hx⟩ : intervalDomain.Point)
  have hlift : intervalDomainLift (v t) x = v t (⟨x, hx⟩ : intervalDomain.Point) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact hconst.trans_le hxlow
theorem intervalDomain_weighted_one_add_v_integral_lift
    {f : intervalDomain.Point → ℝ} {q beta : ℝ} :
    intervalDomain.integral
        (fun x => (intervalDomain.gradNorm f x) ^ (2 * q) /
          (1 + f x) ^ ((1 + beta) * q)) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          (1 + intervalDomainLift f y) ^ ((1 + beta) * q) := by
  change intervalDomainIntegral
      (fun x => (intervalDomainGradNorm f x) ^ (2 * q) /
        (1 + f x) ^ ((1 + beta) * q)) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
theorem intervalDomain_power_integral_lift_prime
    {f : intervalDomain.Point → ℝ} {q : ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ q := by
  change intervalDomainIntegral (fun x => f x ^ q) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem crossDiffusion_pointwise_young_weighted
    {u ux vx den eps pExp : ℝ}
    (hu : 0 < u) (hden : 0 < den) (heps : 0 < eps) :
    u ^ (pExp - 1) * |ux| * |vx| / den ≤
      eps * (u ^ (pExp - 2) * |ux| ^ 2) +
        (1 / (4 * eps)) * (u ^ pExp * (|vx| ^ 2 / den ^ 2)) := by
  let A : ℝ := u ^ ((pExp - 2) / 2) * |ux|
  let B : ℝ := u ^ (pExp / 2) * |vx| / den
  have h4eps : 0 < 4 * eps := by positivity
  have hY : A * B ≤ eps * A ^ 2 + B ^ 2 / (4 * eps) := by
    have hmul : (4 * eps) * (A * B) ≤
        (4 * eps) * (eps * A ^ 2 + B ^ 2 / (4 * eps)) := by
      field_simp [ne_of_gt h4eps]
      nlinarith [sq_nonneg (2 * eps * A - B)]
    exact le_of_mul_le_mul_left hmul h4eps
  have hleft : A * B = u ^ (pExp - 1) * |ux| * |vx| / den := by
    dsimp [A, B]
    have hpow : u ^ ((pExp - 2) / 2) * u ^ (pExp / 2) = u ^ (pExp - 1) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    calc
      u ^ ((pExp - 2) / 2) * |ux| * (u ^ (pExp / 2) * |vx| / den) =
          (u ^ ((pExp - 2) / 2) * u ^ (pExp / 2)) * |ux| * |vx| / den := by ring
      _ = u ^ (pExp - 1) * |ux| * |vx| / den := by rw [hpow]
  have hA2 : A ^ 2 = u ^ (pExp - 2) * |ux| ^ 2 := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast hu.le ((pExp - 2) / 2) 2]
    ring_nf
  have hB2 : B ^ 2 / (4 * eps) =
      (1 / (4 * eps)) * (u ^ pExp * (|vx| ^ 2 / den ^ 2)) := by
    dsimp [B]
    rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hu.le (pExp / 2) 2]
    field_simp [ne_of_gt hden, ne_of_gt h4eps]
    ring_nf
  calc
    u ^ (pExp - 1) * |ux| * |vx| / den = A * B := hleft.symm
    _ ≤ eps * A ^ 2 + B ^ 2 / (4 * eps) := hY
    _ = eps * (u ^ (pExp - 2) * |ux| ^ 2) +
        (1 / (4 * eps)) * (u ^ pExp * (|vx| ^ 2 / den ^ 2)) := by
      rw [hA2, hB2]
theorem crossDiffusion_power_product_young
    {u Z pExp gamma : ℝ}
    (hu : 0 < u) (hZ : 0 ≤ Z) (hp : 0 < pExp) (hgamma : 0 < gamma) :
    let r := (pExp + gamma) / pExp
    let q := (pExp + gamma) / gamma
    u ^ pExp * Z ≤ u ^ (pExp + gamma) / r + Z ^ q / q := by
  dsimp
  let r : ℝ := (pExp + gamma) / pExp
  let q : ℝ := (pExp + gamma) / gamma
  have hr : 1 < r := by
    dsimp [r]
    rw [one_lt_div hp]
    linarith
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div hgamma]
    linarith
  have hrq : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    dsimp [r, q]
    field_simp [ne_of_gt hp, ne_of_gt hgamma, ne_of_gt (add_pos hp hgamma)]
  have hY := Real.young_inequality_of_nonneg
    (a := u ^ pExp) (b := Z) (Real.rpow_nonneg hu.le _) hZ hrq
  have hupow : (u ^ pExp) ^ r = u ^ (pExp + gamma) := by
    rw [← Real.rpow_mul hu.le]
    dsimp [r]
    have : pExp * ((pExp + gamma) / pExp) = pExp + gamma := by
      field_simp [ne_of_gt hp]
    rw [this]
  simpa [r, q, hupow] using hY
theorem crossDiffusion_weighted_factor_rpow
    {vx v beta q : ℝ} (hv : 0 ≤ v) :
    (|vx| ^ 2 / (1 + v) ^ (2 * beta)) ^ q =
      |vx| ^ (2 * q) / (1 + v) ^ ((2 * beta) * q) := by
  have hbase : 0 ≤ 1 + v := by linarith
  rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hbase _),
    ← Real.rpow_mul hbase]
  have habs : 0 ≤ |vx| := abs_nonneg _
  rw [show |vx| ^ (2 : ℕ) = |vx| ^ (2 : ℝ) by simp,
    ← Real.rpow_mul habs]
end Chemotaxis.Paper2
end
end

open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis

theorem solution
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hbeta : 1 ≤ p.β) {eps pExp : ℝ}
    (heps : 0 < eps) (hpExp : 1 < pExp) :
    ∀ t, 0 < t → t < T →
      intervalDomain.crossDiffusionEnergyTerm p pExp (u t) (v t) ≤
        eps * intervalDomain.integral (fun x =>
          (u t x) ^ (pExp - 2) * (intervalDomain.gradNorm (u t) x) ^ 2) +
        intervalDomainSharpCrossDiffusionConstant p pExp eps *
          intervalDomain.integral (fun x => (u t x) ^ (pExp + p.γ)) := by
  let q : ℝ := (pExp + p.γ) / p.γ
  let r : ℝ := (pExp + p.γ) / pExp
  let beta2 : ℝ := 2 * p.β - 1
  have hp : 0 < pExp := zero_lt_one.trans hpExp
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div p.hγ]
    linarith [hp]
  have hr : 1 < r := by
    dsimp [r]
    rw [one_lt_div hp]
    linarith [p.hγ]
  have hbeta2 : 0 ≤ beta2 := by dsimp [beta2]; linarith
  let Mstar : ℝ := intervalDomainWeightedGradientConstant p q
  have hweighted :=
    intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
      hsol hq hbeta2
  let Ceps : ℝ := (1 / (4 * eps)) *
    (1 / r + (Theta_beta beta2) ^ q * Mstar / q)
  intro t ht0 htT
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let UX : ℝ → ℝ := deriv U
  let VX : ℝ → ℝ := deriv V
  let Den : ℝ → ℝ := fun x => (1 + V x) ^ p.β
  let Z : ℝ → ℝ := fun x => |VX x| ^ 2 / (1 + V x) ^ (2 * p.β)
  let Cross : ℝ → ℝ := fun x => U x ^ (pExp - 1) * |UX x| * |VX x| / Den x
  let Grad : ℝ → ℝ := fun x => U x ^ (pExp - 2) * |UX x| ^ 2
  let High : ℝ → ℝ := fun x => U x ^ (pExp + p.γ)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2 U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hCv : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUXcont : ContinuousOn UX (Set.Icc (0 : ℝ) 1) := by
    have hd0 : derivWithin U (Set.Icc (0 : ℝ) 1) 0 = 0 := by
      simpa [U] using intervalDomain_solution_derivWithin_u_left_zero hsol ht0 htT
    have hd1 : derivWithin U (Set.Icc (0 : ℝ) 1) 1 = 0 := by
      simpa [U] using intervalDomain_solution_derivWithin_u_right_zero hsol ht0 htT
    simpa [UX] using deriv_intervalDomainLift_continuousOn_Icc_of_regularity hCu hd0 hd1
  have hVXcont : ContinuousOn VX (Set.Icc (0 : ℝ) 1) := by
    simpa [VX, V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hDenpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Den x := by
    intro x hx
    exact Real.rpow_pos_of_pos (by have := hVpos x hx; linarith) _
  have hCrossCont : ContinuousOn Cross (Set.Icc (0 : ℝ) 1) := by
    dsimp [Cross]
    have huPow : ContinuousOn (fun x => U x ^ (pExp - 1))
        (Set.Icc (0 : ℝ) 1) :=
      hCu.continuousOn.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hdenCont : ContinuousOn Den (Set.Icc (0 : ℝ) 1) := by
      dsimp [Den]
      exact (continuousOn_const.add hCv.continuousOn).rpow_const
        (fun x hx => Or.inl (ne_of_gt (show 0 < 1 + V x by
          have := hVpos x hx
          linarith)))
    exact ((huPow.mul hUXcont.abs).mul hVXcont.abs).div hdenCont
      (fun x hx => ne_of_gt (hDenpos x hx))
  have hGradCont : ContinuousOn Grad (Set.Icc (0 : ℝ) 1) := by
    exact (hCu.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul (hUXcont.abs.pow 2)
  have hZCont : ContinuousOn Z (Set.Icc (0 : ℝ) 1) := by
    dsimp [Z]
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hCv.continuousOn
    have hden : ContinuousOn (fun x => (1 + V x) ^ (2 * p.β))
        (Set.Icc (0 : ℝ) 1) :=
      hbase.rpow_const (fun x hx => Or.inl (by
        have := hVpos x hx
        linarith))
    exact (hVXcont.abs.pow 2).div hden (fun x hx => ne_of_gt
      (Real.rpow_pos_of_pos (by have := hVpos x hx; linarith) _))
  have hHighCont : ContinuousOn High (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hCrossInt : IntervalIntegrable Cross volume 0 1 := by
    have hc : ContinuousOn Cross (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hCrossCont
    exact hc.intervalIntegrable
  have hGradInt : IntervalIntegrable Grad volume 0 1 := by
    have hc : ContinuousOn Grad (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hGradCont
    exact hc.intervalIntegrable
  have hZContPow : ContinuousOn (fun x => Z x ^ q) (Set.Icc (0 : ℝ) 1) :=
    hZCont.rpow_const (fun _ _ => Or.inr (zero_lt_one.trans hq).le)
  have hZPowInt : IntervalIntegrable (fun x => Z x ^ q) volume 0 1 := by
    have hc : ContinuousOn (fun x => Z x ^ q) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hZContPow
    exact hc.intervalIntegrable
  have hHighInt : IntervalIntegrable High volume 0 1 := by
    have hc : ContinuousOn High (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hHighCont
    exact hc.intervalIntegrable
  have hUZCont : ContinuousOn (fun x => U x ^ pExp * Z x) (Set.Icc (0 : ℝ) 1) :=
    (hCu.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hZCont
  have hUZInt : IntervalIntegrable (fun x => U x ^ pExp * Z x) volume 0 1 := by
    have hc : ContinuousOn (fun x => U x ^ pExp * Z x) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hUZCont
    exact hc.intervalIntegrable
  have hfirstPoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Cross x ≤ eps * Grad x + (1 / (4 * eps)) * (U x ^ pExp * Z x) := by
    intro x hx
    have hden2 : Den x ^ 2 = (1 + V x) ^ (2 * p.β) := by
      dsimp [Den]
      rw [← Real.rpow_mul_natCast (by have := hVpos x hx; linarith) p.β 2]
      congr 1
      ring
    simpa [Cross, Grad, Z, mul_assoc, hden2] using
      (crossDiffusion_pointwise_young_weighted
        (u := U x) (ux := UX x) (vx := VX x) (den := Den x)
        (eps := eps) (pExp := pExp) (hUpos x hx) (hDenpos x hx) heps)
  have hfirstInt :
      (∫ x in (0 : ℝ)..1, Cross x) ≤
        eps * (∫ x in (0 : ℝ)..1, Grad x) +
          (1 / (4 * eps)) * (∫ x in (0 : ℝ)..1, U x ^ pExp * Z x) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          eps * Grad x + (1 / (4 * eps)) * (U x ^ pExp * Z x) :=
        intervalIntegral.integral_mono_on (by norm_num) hCrossInt
          ((hGradInt.const_mul eps).add (hUZInt.const_mul (1 / (4 * eps))))
          hfirstPoint
      _ = _ := by
        rw [intervalIntegral.integral_add
            (hGradInt.const_mul eps) (hUZInt.const_mul (1 / (4 * eps))),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsecondPoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      U x ^ pExp * Z x ≤ High x / r + Z x ^ q / q := by
    intro x hx
    have hZnn : 0 ≤ Z x := by
      dsimp [Z]
      exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
        have := hVpos x hx
        linarith) _)
    simpa [High, r, q] using crossDiffusion_power_product_young
      (hUpos x hx) hZnn hp p.hγ
  have hsecondInt :
      (∫ x in (0 : ℝ)..1, U x ^ pExp * Z x) ≤
        (1 / r) * (∫ x in (0 : ℝ)..1, High x) +
          (1 / q) * (∫ x in (0 : ℝ)..1, Z x ^ q) := by
    have hright : IntervalIntegrable
        (fun x => High x / r + Z x ^ q / q) volume 0 1 :=
      (hHighInt.div_const r).add (hZPowInt.div_const q)
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, High x / r + Z x ^ q / q :=
        intervalIntegral.integral_mono_on (by norm_num) hUZInt hright hsecondPoint
      _ = _ := by
        rw [intervalIntegral.integral_add (hHighInt.div_const r) (hZPowInt.div_const q),
          intervalIntegral.integral_div, intervalIntegral.integral_div]
        ring
  have hZpowEq :
      (∫ x in (0 : ℝ)..1, Z x ^ q) =
        ∫ x in (0 : ℝ)..1,
          |VX x| ^ (2 * q) / (1 + V x) ^ ((1 + beta2) * q) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hx
    dsimp [Z]
    rw [crossDiffusion_weighted_factor_rpow (hVpos x hx).le]
    congr 2
    dsimp [beta2]
    ring
  have hw := (hweighted t ht0 htT).2
  rw [intervalDomain_weighted_one_add_v_integral_lift,
    intervalDomain_power_integral_lift_prime] at hw
  have hgammaq : p.γ * q = pExp + p.γ := by
    dsimp [q]
    field_simp [ne_of_gt p.hγ]
  have hZbound :
      (∫ x in (0 : ℝ)..1, Z x ^ q) ≤
        (Theta_beta beta2) ^ q * Mstar *
          (∫ x in (0 : ℝ)..1, High x) := by
    rw [hZpowEq]
    simpa [V, U, VX, High, hgammaq] using hw
  have hUZbound :
      (∫ x in (0 : ℝ)..1, U x ^ pExp * Z x) ≤
        (1 / r + (Theta_beta beta2) ^ q * Mstar / q) *
          (∫ x in (0 : ℝ)..1, High x) := by
    calc
      _ ≤ (1 / r) * (∫ x in (0 : ℝ)..1, High x) +
          (1 / q) * (∫ x in (0 : ℝ)..1, Z x ^ q) := hsecondInt
      _ ≤ (1 / r) * (∫ x in (0 : ℝ)..1, High x) +
          (1 / q) * ((Theta_beta beta2) ^ q * Mstar *
            (∫ x in (0 : ℝ)..1, High x)) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hZbound
            (show 0 ≤ (1 / q : ℝ) by positivity))
      _ = _ := by ring
  have hfinalRaw :
      (∫ x in (0 : ℝ)..1, Cross x) ≤
        eps * (∫ x in (0 : ℝ)..1, Grad x) +
          Ceps * (∫ x in (0 : ℝ)..1, High x) := by
    calc
      _ ≤ eps * (∫ x in (0 : ℝ)..1, Grad x) +
          (1 / (4 * eps)) * (∫ x in (0 : ℝ)..1, U x ^ pExp * Z x) := hfirstInt
      _ ≤ eps * (∫ x in (0 : ℝ)..1, Grad x) +
          (1 / (4 * eps)) *
            ((1 / r + (Theta_beta beta2) ^ q * Mstar / q) *
              (∫ x in (0 : ℝ)..1, High x)) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hUZbound
            (show 0 ≤ (1 / (4 * eps) : ℝ) by positivity))
      _ = _ := by dsimp [Ceps]; ring
  change (∫ x in (0 : ℝ)..1, Cross x) ≤
    eps * intervalDomain.integral
      (fun x => (u t x) ^ (pExp - 2) * (intervalDomain.gradNorm (u t) x) ^ 2) +
    Ceps * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.γ))
  rw [intervalDomain_weightedGradient_integral_lift (f := u t),
    intervalDomain_integral_power_lift (f := u t)]
  simpa [Cross, Grad, High, U, V, UX, VX, Den, Ceps, Mstar,
    intervalDomainSharpCrossDiffusionConstant, q, r, beta2] using hfinalRaw

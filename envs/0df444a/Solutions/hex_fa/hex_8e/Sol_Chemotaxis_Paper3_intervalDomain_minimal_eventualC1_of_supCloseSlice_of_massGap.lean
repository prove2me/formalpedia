-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:03:20.20382+00:00
-- url     : https://prove2.me/submissions/3943ff14-7d30-44f5-8e0f-c06a872d72e1

import Definitions.hex_bb.hex_80.Def_Chemotaxis_Paper2_IntervalDomainGlueExtension
import Definitions.hex_d1.hex_6d.Def_Chemotaxis_Paper2_IntervalDomainL2UDifferenceEnergy
import Definitions.hex_c0.hex_f4.Def_Chemotaxis_Paper3_IntervalDomainMinimalWeakSupBasinEntry
import Definitions.hex_39.hex_ec.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeContinuity
import Mathlib
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_9a.hex_73.Thm_Chemotaxis_Paper3_intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small
import Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Range boundedness of `|u t ·|` for a classical solution at an interior time.**

For an `IsPaper2ClassicalSolution` and every interior time `t ∈ (0,T)`, the
absolute-value range `{|u t x| : x : intervalDomainPoint}` is bounded above.

Proof: conjunct (7) of `intervalDomainClassicalRegularity` provides
`ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1)`, hence
`ContinuousOn (intervalDomainLift (u t)) (Icc 0 1)`; composing with `|·|`
gives a continuous function on the compact `Icc 0 1`, whose image is bounded
above.  For every `x : intervalDomainPoint`, `intervalDomainLift (u t) x.1 =
u t x` (since `x.1 ∈ Icc 0 1`), so the absolute-value range over the subtype
embeds into the absolute-value image over `Icc 0 1`, which is bounded.

This is the internal discharge for the `hrangeBounded` data hypothesis of the
`no_hreach` umbrella in `IntervalDomainTheorem11Umbrella.lean`. -/
theorem classicalSolution_u_range_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
  classical
  -- conjunct (7): closed-domain `C²` regularity of the lift on `Icc 0 1`.
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  -- image of `|lift (u t)|` over the compact `Icc 0 1` is bounded above.
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  -- bound at `x.1 ∈ Icc 0 1`.
  have hBx : |intervalDomainLift (u t) x.1| ≤ B := hB ⟨x.1, x.2, rfl⟩
  -- `intervalDomainLift (u t) x.1 = u t x`.
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply _ _
  simpa only [hlift] using hBx
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory Filter
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalCoupledClassicalBallEstimates
open Chemotaxis.IntervalDomainExistence
open scoped Topology
namespace Chemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Zero endpoint derivative of any lift at `x = 0`.**  For every
`g : intervalDomainPoint → ℝ`, the zero-extension `intervalDomainLift g` has
`deriv … 0 = 0`: if it is differentiable at `0` the constant-`0` left side pins
the derivative to `0`; otherwise `deriv` is `0` by convention. -/
theorem intervalDomainLift_deriv_at_zero_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 0
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Iio (0 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.1 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 0 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Iio (0 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Iio (0 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Zero endpoint derivative of any lift at `x = 1`** (right-endpoint mirror of
`intervalDomainLift_deriv_at_zero_eq_zero`). -/
theorem intervalDomainLift_deriv_at_one_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 1
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Ioi (1 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 1 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Ioi (1 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi (1 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Ioi (1 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
end Chemotaxis
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.UniformContinuation
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Interior slice of a classical solution satisfies PID.** -/
theorem classicalSolution_slice_positiveInitialDatum
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    PositiveInitialDatum intervalDomain (u τ) := by
  have hC2 := (hsol.regularity.2.2.2.2.1 τ hτ).1
  have hcontOn : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    hC2.1.continuousOn
  have hcont : Continuous (u τ) := by
    have hcomp := hcontOn.comp_continuous continuous_subtype_val (fun x => x.2)
    exact hcomp.congr (fun x => by
      simp only [Function.comp]
      exact intervalDomainLift_coe_apply (u τ) x)
  have hbdd := classicalSolution_u_range_bddAbove hsol hτ
  exact ⟨⟨hbdd, hcont⟩, fun x _hx => hsol.u_pos_prime hτ.1 hτ.2⟩
end Chemotaxis.Paper2.UniformContinuation
end
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.TimeShift
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Time-shift of a classical solution**, given regularity time-shift.

If `(u, v)` is a classical solution on `[0, T]` and `0 < τ < T`, then
`(u(· + τ), v(· + τ))` is a classical solution on `[0, T − τ]`.
PDE autonomy: positivity, PDE, Neumann all hold at shifted times. -/
theorem classicalSolution_timeShift
    (hRegShift : RegularityTimeShiftWorks)
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T) :
    IsPaper2ClassicalSolution intervalDomain p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨hT_pos, hreg, hpos_u, hpos_v, hpde_u, hpde_v, hneumann⟩ := hsol
  refine ⟨by linarith, hRegShift hreg hτ_pos hτ_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x ht htTτ; exact hpos_u (t + τ) x (by linarith) (by linarith)
  · intro t x ht htTτ; exact hpos_v (t + τ) x (by linarith) (by linarith)
  · intro t x ht htTτ hx
    have hpde := hpde_u (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomain] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    have : deriv (fun s => u (s + τ) x) t = deriv (fun s => u s x) (t + τ) :=
      deriv_comp_add_const (f := fun s => u s x) (a := τ) t
    rw [this]; exact hpde
  · intro t x ht htTτ hx
    exact hpde_v (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht htTτ hx
    exact hneumann (t + τ) x (by linarith) (by linarith) hx
end Chemotaxis.Paper2.TimeShift
end
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.GlueExtension
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Initial trace of the time-shifted solution.**

If `(u,v)` is a classical solution on `[0,T]` and `0 < τ < T`, then the
time-shifted function `t ↦ u(t+τ)` has `u τ` as its initial trace.
This follows from joint continuity of `(t,x) ↦ u(t)(x)` (conjunct 9 of
regularity) combined with Heine-Cantor compactness on `[0,1]`. -/
theorem timeShiftInitialTraceWorks : TimeShiftInitialTraceWorks := by
  intro p T u v hsol τ hτ_pos hτ_lt ε hε
  -- Conjunct (9): joint ContinuousOn of (t,x) ↦ intervalDomainLift (u t) x on Ioo 0 T ×ˢ Icc 0 1
  have hcont9 : ContinuousOn
      (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Set.Ioo 0 T ×ˢ Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.2.2).1
  have hτ_in : τ ∈ Set.Ioo (0 : ℝ) T := ⟨hτ_pos, hτ_lt⟩
  -- Heine-Cantor: uniform modulus over the compact fibre Icc 0 1
  obtain ⟨nbhd, hnbhd_mem, hnbhd⟩ :=
    IsCompact.mem_uniformity_of_prod (k := Set.Icc (0 : ℝ) 1) isCompact_Icc
      hcont9 hτ_in (Metric.dist_mem_uniformity hε)
  rw [Metric.mem_nhdsWithin_iff] at hnbhd_mem
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnbhd_mem
  have hTτ_pos : 0 < T - τ := by linarith
  refine ⟨min (δ₀ / 2) ((T - τ) / 2), by positivity, ?_⟩
  intro t ht_pos ht_lt
  have ht_δ₀ : t < δ₀ := by
    have := lt_of_lt_of_le ht_lt (min_le_left _ _); linarith
  have ht_Tτ : t < T - τ := by
    have := lt_of_lt_of_le ht_lt (min_le_right _ _); linarith
  have htτ_in : t + τ ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hdist_tτ : dist (t + τ) τ < δ₀ := by
    rw [Real.dist_eq]; ring_nf; rw [abs_of_pos ht_pos]; exact ht_δ₀
  have htτ_in_nbhd : t + τ ∈ nbhd :=
    hδ₀_sub ⟨Metric.mem_ball.mpr hdist_tτ, htτ_in⟩
  -- Pointwise: |u(t+τ)(x) - u(τ)(x)| < ε for all x : intervalDomainPoint
  have hpt : ∀ x : intervalDomainPoint, |u (t + τ) x - u τ x| < ε := by
    intro x
    have hmem := hnbhd (t + τ) htτ_in_nbhd x.1 x.2
    -- hmem : (intervalDomainLift (u (t+τ)) x.1, intervalDomainLift (u τ) x.1) ∈
    --        {p | dist p.1 p.2 < ε}
    -- i.e., dist (intervalDomainLift (u (t+τ)) x.1) (intervalDomainLift (u τ) x.1) < ε
    have h1 : intervalDomainLift (u (t + τ)) x.1 = u (t + τ) x := by
      unfold intervalDomainLift
      exact (dif_pos x.2).trans (by exact congrArg (u (t + τ)) (Subtype.coe_eta x x.2))
    have h2 : intervalDomainLift (u τ) x.1 = u τ x := by
      unfold intervalDomainLift
      exact (dif_pos x.2).trans (by exact congrArg (u τ) (Subtype.coe_eta x x.2))
    simp only [Set.mem_ofPred_eq] at hmem
    rw [h1, h2] at hmem
    rwa [Real.dist_eq] at hmem
  -- Reduce supNorm goal to the pointwise bound
  change intervalDomainSupNorm (fun x => u (t + τ) x - u τ x) < ε
  unfold intervalDomainSupNorm
  have : Nonempty intervalDomainPoint := ⟨⟨0, le_refl _, zero_le_one⟩⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont_tτ : Continuous (u (t + τ)) := by
    have hco := _root_.Chemotaxis.Paper2.solution_lift_continuousOn_Icc hsol htτ_in
    have hcomp := hco.comp_continuous continuous_subtype_val
        (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by
      simp only [Function.comp]
      unfold intervalDomainLift
      exact (dif_pos x.2).trans (congrArg (u (t + τ)) (Subtype.coe_eta x x.2)))
  have hcont_τ : Continuous (u τ) := by
    have hco := _root_.Chemotaxis.Paper2.solution_lift_continuousOn_Icc hsol hτ_in
    have hcomp := hco.comp_continuous continuous_subtype_val
        (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by
      simp only [Function.comp]
      unfold intervalDomainLift
      exact (dif_pos x.2).trans (congrArg (u τ) (Subtype.coe_eta x x.2)))
  have hf_cont : Continuous (fun x : intervalDomainPoint => |u (t + τ) x - u τ x|) :=
    (hcont_tτ.sub hcont_τ).abs
  -- The range is compact (hence closed), so sSup is attained
  have hrange_ne :
      (Set.range (fun x : intervalDomainPoint => |u (t + τ) x - u τ x|)).Nonempty :=
    Set.range_nonempty _
  have hrange_bdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u (t + τ) x - u τ x|)) :=
    ⟨ε, fun _ ⟨x, hx⟩ => hx ▸ le_of_lt (hpt x)⟩
  have hrange_closed : IsClosed
      (Set.range (fun x : intervalDomainPoint => |u (t + τ) x - u τ x|)) :=
    (isCompact_range hf_cont).isClosed
  obtain ⟨x_max, hx_max⟩ :=
    Set.mem_range.mp (hrange_closed.csSup_mem hrange_ne hrange_bdd)
  rw [← hx_max]
  exact hpt x_max
end Chemotaxis.Paper2.GlueExtension
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.HeatKernelGradientEstimates
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paper3ResolvedSourceValue_series_summable
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    Summable fun k : ℕ =>
      a k * intervalNeumannResolverWeight p k *
        unitIntervalCosineMode k x := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverWeight p k * unitIntervalCosineMode k x
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  have hprod : Summable fun k : ℕ => a k * m k := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((ha.add hm).mul_left (1 / 2))
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a k), sq_abs (m k),
      sq_nonneg (|a k| - |m k|)]
  convert hprod using 1
  funext k
  dsimp [m]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ResolvedSourceValue_add
    (p : CM2Params) {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (hb : Summable fun k => (b k) ^ 2) (x : ℝ) :
    paper3ResolvedSourceValue p (fun k => a k + b k) x =
      paper3ResolvedSourceValue p a x + paper3ResolvedSourceValue p b x := by
  unfold paper3ResolvedSourceValue
  rw [← (paper3ResolvedSourceValue_series_summable p ha x).tsum_add
    (paper3ResolvedSourceValue_series_summable p hb x)]
  refine tsum_congr (fun k => ?_)
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Real
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact value-series decomposition of the elliptic signal perturbation. -/
theorem paper3IntervalResolver_value_sub_eq_signalComponents
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1)
    (hsource_u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2)
    (hsource_star : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2)
    (hsource_lin : Summable fun k : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2)
    (hsource_rem : Summable fun k : ℕ =>
      (paper3QuadraticEllipticSourceCoeffReal p uStar u k) ^ 2)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x -
        intervalNeumannResolverR p (fun _ => uStar) x =
      paper3LinearSignalValue p uStar u x.1 +
        paper3QuadraticSignalValue p uStar u x.1 := by
  rw [resolverR_apply_eq, resolverR_apply_eq]
  have hsub :=
    (resolver_cosineSeries_summable_of_sourceL2 p hsource_u x.1).tsum_sub
      (resolver_cosineSeries_summable_of_sourceL2 p hsource_star x.1)
  simp only [unitIntervalCosineMode] at hsub
  rw [← hsub]
  simp only [paper3LinearSignalValue, paper3QuadraticSignalValue]
  rw [← paper3ResolvedSourceValue_add p hsource_lin hsource_rem x.1]
  unfold paper3ResolvedSourceValue
  refine tsum_congr (fun k => ?_)
  have hsplit := intervalNeumannResolverCoeff_split
    p uStar u k hlin hrem
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  rw [hre, paper3IntervalEllipticLinearResolvedCoeff_re_eq,
    paper3IntervalEllipticRemainderResolvedCoeff_re_eq]
  simp only [unitIntervalCosineMode]
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann resolver of the constant density `uStar` is the constant
`nu*uStar^gamma/mu`. -/
theorem intervalNeumannResolverR_const
    (p : CM2Params) (uStar : ℝ) (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x =
      p.ν * uStar ^ p.γ / p.μ := by
  rw [resolverR_apply_eq]
  have hterm : ∀ k : ℕ,
      (intervalNeumannResolverCoeff p (fun _ => uStar) k).re *
          Real.cos ((k : ℝ) * Real.pi * x.1) =
        cosineCoeffs (fun _ : ℝ => p.ν * uStar ^ p.γ) k *
          unitIntervalCosineMode k x.1 /
            (p.μ + unitIntervalCosineEigenvalue k) := by
    intro k
    rw [resolverCoeff_re_eq,
      intervalNeumannResolverSourceCoeff_const_re]
    simp only [unitIntervalCosineMode, unitIntervalCosineEigenvalue,
      unitIntervalNeumannSpectrum]
    ring
  rw [tsum_congr hterm]
  exact const_reconstruction p (p.ν * uStar ^ p.γ) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium elliptic relation identifies the constant resolver with
the prescribed chemical equilibrium. -/
theorem intervalNeumannResolverR_const_eq_vStar
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x = vStar := by
  rw [intervalNeumannResolverR_const]
  rw [div_eq_iff p.hμ.ne']
  simpa [mul_comm] using heq.elliptic_relation.symm
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem IntervalDomainX2SigmaRealizationBounds.local_envelope_bounds
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (H : IntervalDomainX2SigmaRealizationBounds sigma uStar w)
    (hsmall : intervalDomainX2SigmaDistance sigma uStar w ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar w
    0 ≤ M ∧ M ≤ 1 ∧
      (∀ x, |w x - uStar| ≤ M) ∧
      (∀ x, intervalDomain.gradNorm (fun y => w y - uStar) x ≤ M) := by
  dsimp only
  let C := intervalDomainX2SigmaC1Envelope sigma
  let d := intervalDomainX2SigmaDistance sigma uStar w
  have hC : 0 < C := intervalDomainX2SigmaC1Envelope_pos sigma
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsmallOne : d ≤ 1 / C :=
    hsmall.trans (min_le_right _ _)
  have hM1 : C * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsmallOne hC.le
    field_simp [hC.ne'] at this
    exact this
  have hvalueTrace : intervalDomainX2SigmaValueTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaDerivativeTrace_nonneg sigma]
  have hderivTrace : intervalDomainX2SigmaDerivativeTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaValueTrace_nonneg sigma]
  refine ⟨mul_nonneg hC.le hd, hM1, ?_, ?_⟩
  · intro x
    calc
      |w x - uStar| ≤ intervalDomainX2SigmaValueTrace sigma * d := H.value_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hvalueTrace hd
  · intro x
    calc
      intervalDomain.gradNorm (fun y => w y - uStar) x ≤
          intervalDomainX2SigmaDerivativeTrace sigma * d := H.gradient_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hderivTrace hd
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalSupNorm_le_of_pointwise_abs
    {f : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : intervalDomain.supNorm f ≤ M := by
  have hM0 : 0 ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact (abs_nonneg (f x0)).trans (hM x0)
  change intervalDomainSupNorm f ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le (by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hM x) hM0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete `C1` distance of one realized profile is controlled by its strong
coefficient norm. -/
theorem IntervalDomainX2SigmaRealizationBounds.c1Distance_le
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (H : IntervalDomainX2SigmaRealizationBounds sigma uStar w) :
    intervalDomainSectorialC1Distance w (fun _ => uStar) ≤
      (intervalDomainX2SigmaValueTrace sigma +
        intervalDomainX2SigmaDerivativeTrace sigma) *
          intervalDomainX2SigmaDistance sigma uStar w := by
  have hvalue : intervalDomain.supNorm (fun x => w x - uStar) ≤
      intervalDomainX2SigmaValueTrace sigma *
        intervalDomainX2SigmaDistance sigma uStar w :=
    intervalSupNorm_le_of_pointwise_abs H.value_bound
  have hgrad : intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => w y - uStar) x) ≤
      intervalDomainX2SigmaDerivativeTrace sigma *
        intervalDomainX2SigmaDistance sigma uStar w := by
    apply intervalSupNorm_le_of_pointwise_abs
    intro x
    have hnonneg : 0 ≤
        intervalDomain.gradNorm (fun y => w y - uStar) x := by
      change 0 ≤ |deriv (intervalDomainLift (fun y => w y - uStar)) x.1|
      exact abs_nonneg _
    simpa [abs_of_nonneg hnonneg] using H.gradient_bound x
  unfold intervalDomainSectorialC1Distance
  calc
    intervalDomain.supNorm (fun x => w x - uStar) +
        intervalDomain.supNorm
          (fun x => intervalDomain.gradNorm (fun y => w y - uStar) x) ≤
      intervalDomainX2SigmaValueTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w +
        intervalDomainX2SigmaDerivativeTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w := add_le_add hvalue hgrad
    _ = _ := by ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadius_le_positivity
    (p : CM2Params) (sigma uStar vStar gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomainStrongBootstrapRadius p sigma uStar vStar gap heq ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar := by
  unfold intervalDomainStrongBootstrapRadius
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadius_quadratic_small
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstant
          p sigma uStar vStar heq) *
        intervalDomainStrongBootstrapRadius
            p sigma uStar vStar gap heq ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
      intervalDomainStrongBootstrapRadius p sigma uStar vStar gap heq / 4 := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstant
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  let r := intervalDomainStrongBootstrapRadius
    p sigma uStar vStar gap heq
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstant_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  have hr : 0 < r := by
    simpa [r] using intervalDomainStrongBootstrapRadius_pos
      p heq hgap hsigma hsigma1
  have hrDen : r ≤ 1 / (8 * A + 1) := by
    dsimp [r, intervalDomainStrongBootstrapRadius]
    exact min_le_right _ _
  have hden : 0 < 8 * A + 1 := by positivity
  have hmul : (8 * A + 1) * r ≤ 1 := by
    have hraw : r * (8 * A + 1) ≤ 1 :=
      (le_div_iff₀ hden).mp hrDen
    nlinarith
  have hAr : 8 * A * r ≤ 1 := by nlinarith [hr.le]
  have hquad := mul_le_mul_of_nonneg_right hAr hr.le
  change C * K * r ^ 2 * M ≤ r / 4
  dsimp [A] at hquad
  nlinarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The uniform elliptic value/gradient estimates specialized to a realized
`X_2^sigma` slice. -/
theorem paper3SignalComponents_strong_bounds_of_X2Sigma_ball
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar (u t)
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2 := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let M := intervalDomainX2SigmaC1Envelope sigma * d
  have henv := Hreal.local_envelope_bounds hsmall
  have hM0 : 0 ≤ M := by simpa [M, d] using henv.1
  have hvalue : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ M := by
    simpa [M, d] using henv.2.2.1
  have hdistPos : d ≤ intervalDomainX2SigmaPositivityRadius sigma uStar :=
    hsmall.trans (min_le_left _ _)
  have hnearAbs : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ uStar / 2 := by
    intro x
    let Cinf := intervalDomainX2SigmaValueTrace sigma
    have hCinf : 0 ≤ Cinf := intervalDomainX2SigmaValueTrace_nonneg sigma
    have hden : 0 < 1 + Cinf := by linarith
    calc
      |u t x - uStar| ≤ Cinf * d := Hreal.value_bound x
      _ ≤ Cinf * intervalDomainX2SigmaPositivityRadius sigma uStar :=
        mul_le_mul_of_nonneg_left hdistPos hCinf
      _ = (uStar / 2) * (Cinf / (1 + Cinf)) := by
        dsimp [Cinf, intervalDomainX2SigmaPositivityRadius]
        field_simp [hden.ne']
      _ ≤ uStar / 2 := by
        have hfrac : Cinf / (1 + Cinf) ≤ 1 := by
          rw [div_le_one hden]
          linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (by linarith [heq.u_pos])
  have hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    have ha := hnearAbs xp
    have hlift : intervalDomainLift (u t) x = u t xp := by
      simp [intervalDomainLift, xp, hx]
    rw [hlift]
    exact ⟨by linarith [neg_le_of_abs_le ha], by linarith [le_of_abs_le ha]⟩
  have hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    simpa [paper3IntervalPerturbationProfile, intervalDomainLift, xp, hx]
      using hvalue xp
  have hphiCont : ContinuousOn
      (paper3IntervalPerturbationProfile uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    have huCont : ContinuousOn (intervalDomainLift (u t))
        (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    exact huCont.sub continuousOn_const
  have hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M :=
    intervalL2Size_le_of_pointwise_abs_bound hM0 hphi
      (fun x hx => hphi_sup x (Set.Ioo_subset_Icc_self hx))
  rcases paper3SignalSourceRegularity_of_classical_slice hsol ht heq with
    ⟨⟨Hlin, Hquad⟩⟩
  simpa [M, d] using
    paper3SignalComponents_strong_bounds_uniform
      p heq.u_pos hM0 (u t) hu_near hphi
        Hlin.profile_aestronglyMeasurable
        Hquad.profile_aestronglyMeasurable hphi_sup hphi_l2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Subtracting a spatial constant does not change the concrete derivative
part of the interval `C¹` gauge, including at the two zero-extension
endpoints. -/
theorem intervalDomain_gradNorm_sub_const_eq
    (f : intervalDomainPoint → ℝ) (c : ℝ) (x : intervalDomainPoint) :
    intervalDomain.gradNorm (fun y => f y - c) x =
      |deriv (intervalDomainLift f) x.1| := by
  change |deriv (intervalDomainLift (fun y => f y - c)) x.1| = _
  by_cases hx0 : x.1 = 0
  · rw [hx0, intervalDomainLift_deriv_at_zero_eq_zero,
      intervalDomainLift_deriv_at_zero_eq_zero]
  by_cases hx1 : x.1 = 1
  · rw [hx1, intervalDomainLift_deriv_at_one_eq_zero,
      intervalDomainLift_deriv_at_one_eq_zero]
  have hx : x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0),
      lt_of_le_of_ne x.2.2 hx1⟩
  have hevent : Filter.EventuallyEq (nhds x.1)
      (intervalDomainLift (fun y => f y - c))
      (fun z => intervalDomainLift f z - c) := by
    refine Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro z hz
    simp [intervalDomainLift, Set.Ioo_subset_Icc_self hz]
  rw [hevent.deriv_eq, deriv_sub_const]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainSupNorm_le_of_pointwise_abs
    {f : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : intervalDomain.supNorm f ≤ M := by
  have hM0 : 0 ≤ M := by
    let x₀ : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact (abs_nonneg (f x₀)).trans (hM x₀)
  change intervalDomainSupNorm f ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le (by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hM x) hM0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds (solution_v_eq_resolver_pointwise_Icc) in
/-- On the local strong ball, the elliptically resolved signal is controlled
in the same concrete `C¹` gauge by the strong `u` distance. -/
theorem intervalDomainSignal_c1Distance_le_X2Sigma
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
        intervalDomainX2SigmaC1Envelope sigma *
          intervalDomainX2SigmaDistance sigma uStar (u t) := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let E := intervalDomainX2SigmaC1Envelope sigma
  let M := E * d
  let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
  have henv := Hreal.local_envelope_bounds hsmall
  have hM0 : 0 ≤ M := by simpa [M, E, d] using henv.1
  have hM1 : M ≤ 1 := by simpa [M, E, d] using henv.2.1
  have hC : 0 < C := by
    simpa [C] using paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hsignal := paper3SignalComponents_strong_bounds_of_X2Sigma_ball
    hsol ht heq Hreal hsmall
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice
    (p := p) (uStar := uStar) hsol ht
  have hvalue : ∀ x : intervalDomainPoint,
      |v t x - vStar| ≤ 2 * C * M := by
    intro x
    have hphys :=
      solution_v_eq_resolver_pointwise_Icc
        hsol ht x.2
    have hlift : intervalDomainLift (v t) x.1 = v t x :=
      intervalDomainLift_coe_apply (v t) x
    rw [hlift] at hphys
    have hphys' : intervalNeumannResolverR p (u t) x = v t x := by
      simpa using hphys
    have hsplit := paper3IntervalResolver_value_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverR_const_eq_vStar p heq x
    have heqValue : v t x - vStar =
        paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1 := by
      linarith [hphys']
    rw [heqValue]
    calc
      |paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1| ≤
        |paper3LinearSignalValue p uStar (u t) x.1| +
          |paper3QuadraticSignalValue p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).1
          (hsignal x.1 x.2).2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hgrad : ∀ x : intervalDomainPoint,
      intervalDomain.gradNorm (fun y => v t y - vStar) x ≤ 2 * C * M := by
    intro x
    rw [intervalDomain_gradNorm_sub_const_eq]
    have hphys := solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht x.2
    rw [resolverGradReal_eq p (u t) x] at hphys
    have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverRGrad_const p uStar x
    have heqGrad : deriv (intervalDomainLift (v t)) x.1 =
        paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1 := by
      linarith
    rw [heqGrad]
    calc
      |paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1| ≤
        |paper3LinearSignalGradient p uStar (u t) x.1| +
          |paper3QuadraticSignalGradient p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).2.1
          (hsignal x.1 x.2).2.2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hvalueSup : intervalDomain.supNorm (fun x => v t x - vStar) ≤
      2 * C * M := intervalDomainSupNorm_le_of_pointwise_abs hvalue
  have hgradSup : intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M := by
    apply intervalDomainSupNorm_le_of_pointwise_abs
    intro x
    have hx0 : 0 ≤ intervalDomain.gradNorm (fun y => v t y - vStar) x := by
      change 0 ≤ |deriv (intervalDomainLift (fun y => v t y - vStar)) x.1|
      exact abs_nonneg _
    simpa [abs_of_nonneg hx0] using hgrad x
  unfold intervalDomainSectorialC1Distance
  calc
    intervalDomain.supNorm (fun x => v t x - vStar) +
        intervalDomain.supNorm
          (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M + 2 * C * M := add_le_add hvalueSup hgradSup
    _ = 4 * C * E * d := by simp [M]; ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A positive time translate of a global interval solution is again global. -/
theorem intervalDomain_globalClassicalSolution_timeShift
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal :
      IsPaper2GlobalClassicalSolution intervalDomain p u v)
    {tau : ℝ} (htau : 0 < tau) :
    IsPaper2GlobalClassicalSolution intervalDomain p
      (fun t x => u (t + tau) x) (fun t x => v (t + tau) x) := by
  intro T hT
  have hsum : 0 < T + tau := by linarith
  have hsol := hglobal (T + tau) hsum
  have hshift := TimeShift.classicalSolution_timeShift
    TimeShift.regularityTimeShiftWorks hsol htau (by linarith)
  simpa only [add_sub_cancel_right] using hshift
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The translated global orbit has the original positive slice as initial
trace. -/
theorem intervalDomain_globalClassicalSolution_timeShift_initialTrace
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal :
      IsPaper2GlobalClassicalSolution intervalDomain p u v)
    {tau : ℝ} (htau : 0 < tau) :
    InitialTrace intervalDomain (u tau)
      (fun t x => u (t + tau) x) := by
  let T := tau + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htauT : tau < T := by dsimp [T]; linarith
  exact GlueExtension.timeShiftInitialTraceWorks
    (hglobal T hT) htau htauT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A strictly positive classical slice is an admissible positive datum. -/
theorem intervalDomain_globalClassicalSolution_slice_positiveInitialDatum
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal :
      IsPaper2GlobalClassicalSolution intervalDomain p u v)
    {tau : ℝ} (htau : 0 < tau) :
    PositiveInitialDatum intervalDomain (u tau) := by
  let T := tau + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htauT : tau < T := by dsimp [T]; linarith
  exact UniformContinuation.classicalSolution_slice_positiveInitialDatum
    (hglobal T hT) ⟨htau, htauT⟩
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Public restarted Stage-A estimate for the mass-constrained minimal model. -/
theorem intervalDomainMassX2SigmaDistance_restart_exponential_bound
    {p : CM2Params} {sigma uStar vStar gap a : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0) (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hrestart : intervalDomainX2SigmaDistance sigma uStar (u a) ≤
      intervalDomainStrongBootstrapRadius
        p sigma uStar vStar gap heq / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        intervalDomainStrongBootstrapRadius
            p sigma uStar vStar gap heq *
          Real.exp (-(gap / 4) * tau) := by
  apply intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small
    hglobal hm ha0 hb0 ha heq hgap hsigmaStrong hsigma1 hmass
    (intervalDomainStrongBootstrapRadius_pos p heq hgap.1
      (by linarith) hsigma1)
    (intervalDomainStrongBootstrapRadius_le_positivity
      p sigma uStar vStar gap heq)
    (intervalDomainStrongBootstrapRadius_quadratic_small
      p heq hgap.1 (by linarith) hsigma1)
    hrestart
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Positive-time physical mass is preserved when a global orbit is shifted
by a positive time. -/
theorem hasEquilibriumMassOnPositiveTimes_timeShift
    {u : ℝ → intervalDomainPoint → ℝ} {uStar tau : ℝ}
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (htau : 0 < tau) :
    HasEquilibriumMassOnPositiveTimes intervalDomain
      (fun t x => u (t + tau) x) uStar := by
  intro t ht
  exact hmass (t + tau) (by linarith)
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    {uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    {tau : ℝ} (htau : 0 < tau)
    (hclose :
      let sigma : ℝ := 7 / 8
      let witness := intervalDomainMassSupToStrongBasinEntry
        p (by norm_num : 3 / 4 < sigma) (by norm_num : sigma < 1)
          hm ha0 hb0 heq hgap
      let delta := Classical.choose witness
      SupCloseToConstant intervalDomain (u tau) uStar delta) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomain intervalDomainSectorialStabilityNorms
          u v uStar vStar C rate t₀ := by
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by
    norm_num [sigma]
  have hsigma1 : sigma < 1 := by
    norm_num [sigma]
  let witness := intervalDomainMassSupToStrongBasinEntry
    p hsigmaStrong hsigma1 hm ha0 hb0 heq hgap
  let delta : ℝ := Classical.choose witness
  have hspec := Classical.choose_spec witness
  rcases hspec with ⟨hdelta, T, hT, henter⟩
  change SupCloseToConstant intervalDomain (u tau) uStar delta at hclose
  have hpid :=
    intervalDomain_globalClassicalSolution_slice_positiveInitialDatum
      huv.classical htau
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal :
      IsPaper2GlobalClassicalSolution intervalDomain p us vs := by
    exact intervalDomain_globalClassicalSolution_timeShift huv.classical htau
  have hshiftTrace : InitialTrace intervalDomain (u tau) us := by
    exact intervalDomain_globalClassicalSolution_timeShift_initialTrace
              huv.classical htau
  have hshiftMass :
      HasEquilibriumMassOnPositiveTimes intervalDomain us uStar := by
    exact hasEquilibriumMassOnPositiveTimes_timeShift hmass htau
  have hentry := henter (u tau) hpid hclose us vs
    hshiftGlobal hshiftTrace hshiftMass
  let R : ℝ := intervalDomainStrongBootstrapRadius
    p sigma uStar vStar gap heq
  let rate : ℝ := gap / 4
  let t₀ : ℝ := T + tau
  let Cu : ℝ := intervalDomainX2SigmaValueTrace sigma +
    intervalDomainX2SigmaDerivativeTrace sigma
  let Cv : ℝ := 4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
    intervalDomainX2SigmaC1Envelope sigma
  let C : ℝ := (1 + Cu + Cv) * R * Real.exp (rate * t₀)
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadius_pos
      p heq hgap.1 (by norm_num [sigma] : 0 < sigma) hsigma1
  have hrate : 0 < rate := by
    dsimp [rate]
    linarith [hgap.1]
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  have hCu : 0 ≤ Cu := by
    dsimp [Cu]
    exact add_nonneg (intervalDomainX2SigmaValueTrace_nonneg sigma)
      (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
  have hCv : 0 ≤ Cv := by
    dsimp [Cv]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le)
      (intervalDomainX2SigmaC1Envelope_pos sigma).le
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by linarith) hR) (Real.exp_pos _)
  have hdecay := intervalDomainMassX2SigmaDistance_restart_exponential_bound
    hshiftGlobal hm ha0 hb0 hT heq hgap hsigmaStrong hsigma1
      hshiftMass hentry.2
  refine ⟨C, hC, rate, hrate, t₀, ht₀, ?_⟩
  intro t htt₀
  let r : ℝ := t - t₀
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have htpos : 0 < t := lt_of_lt_of_le ht₀ htt₀
  have htime : T + r + tau = t := by
    dsimp [r, t₀]
    ring
  have hdist : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      R * Real.exp (-rate * r) := by
    simpa [us, R, rate, htime] using hdecay r hr
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  let hsol := huv.classical H hH
  have htmem : t ∈ Set.Ioo (0 : ℝ) H := ⟨htpos, htH⟩
  have hmem : IntervalDomainX2SigmaPerturbation sigma uStar (u t) :=
    intervalDomainX2SigmaPerturbation_of_classical_positive
      hsol htmem hsigma1.le
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have hcont : Continuous (u t) :=
    Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsolM htmem
  have Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) :=
    intervalDomainX2SigmaRealizationBounds_of_continuous
      hsigmaStrong hcont hmem
  have hexple : Real.exp (-rate * r) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [hrate.le, hr]
  have hdistR : intervalDomainX2SigmaDistance sigma uStar (u t) ≤ R := by
    calc
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
          R * Real.exp (-rate * r) := hdist
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hexple hR.le
      _ = R := mul_one R
  have hlocal : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar :=
    hdistR.trans (intervalDomainStrongBootstrapRadius_le_positivity
      p sigma uStar vStar gap heq)
  have huC1 := Hreal.c1Distance_le
  have hvC1 := intervalDomainSignal_c1Distance_le_X2Sigma
    hsol htmem heq Hreal hlocal
  have hsumC1 :
      intervalDomainSectorialC1Distance (u t) (fun _ => uStar) +
          intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
        (Cu + Cv) * intervalDomainX2SigmaDistance sigma uStar (u t) := by
    calc
      _ ≤ Cu * intervalDomainX2SigmaDistance sigma uStar (u t) +
          Cv * intervalDomainX2SigmaDistance sigma uStar (u t) := by
        exact add_le_add (by simpa [Cu] using huC1)
          (by simpa [Cv] using hvC1)
      _ = _ := by ring
  have hexpShift :
      Real.exp (-rate * r) =
        Real.exp (rate * t₀) * Real.exp (-rate * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [r]
    ring
  calc
    intervalDomainSectorialC1Distance (u t) (fun _ => uStar) +
        intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      (Cu + Cv) * intervalDomainX2SigmaDistance sigma uStar (u t) := hsumC1
    _ ≤ (Cu + Cv) * (R * Real.exp (-rate * r)) :=
      mul_le_mul_of_nonneg_left hdist (add_nonneg hCu hCv)
    _ ≤ C * Real.exp (-rate * t) := by
      rw [hexpShift]
      dsimp [C]
      have he0 : 0 ≤ Real.exp (rate * t₀) := (Real.exp_pos _).le
      have het0 : 0 ≤ Real.exp (-rate * t) := (Real.exp_pos _).le
      nlinarith [mul_nonneg hR.le (mul_nonneg he0 het0)]

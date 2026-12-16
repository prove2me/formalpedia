-- Prove2me | solution 1 for Chemotaxis.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:54:05.283275+00:00
-- url     : https://prove2.me/submissions/f9d19c01-f3d6-4af0-91a3-3995e791b0d0

import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_44.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainPersistenceMinimalPhysicalMass
import Mathlib
import Theorems.hex_18.hex_22.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_solutionSlice_le_of_restart_affine_lp
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_03.hex_33.Thm_Chemotaxis_Paper3_exists_minimal_critical_lp_damping_constant
import Theorems.hex_a2.hex_d1.Thm_Chemotaxis_Paper3_exists_uniform_critical_bootstrap_damping
import Theorems.hex_f9.hex_21.Thm_Chemotaxis_Paper3_intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
import Theorems.hex_3d.hex_16.Thm_Chemotaxis_Paper3_intervalDomain_solution_signal_lower_of_mass_upper

set_option maxSynthPendingDepth 3

section
open Filter Set Topology
namespace Chemotaxis.Paper3
noncomputable section
/-- A positive-time differential inequality `E' / p + E ≤ K` forces the
trajectory into the fixed absorbing interval `(-∞, K + 1]`.  No initial
energy occurs in the eventual bound; it only affects the entrance time. -/
theorem eventually_le_add_one_of_linear_damping
    {E : ℝ → ℝ} {p K : ℝ}
    (hp : 0 < p)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (deriv E t) t)
    (hdamp : ∀ t, 0 < t → (1 / p) * deriv E t + E t ≤ K) :
    ∀ᶠ t : ℝ in atTop, E t ≤ K + 1 := by
  have hpoint : ∀ t, 1 ≤ t →
      E t ≤ K + (E 1 - K) * Real.exp (-p * (t - 1)) := by
    intro t ht
    have hcont : ContinuousOn E (Set.Icc (1 : ℝ) t) := by
      intro s hs
      exact (hderiv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
    have hbound : ∀ s ∈ Set.Ico (1 : ℝ) t,
        deriv E s ≤ -p * E s + p * K := by
      intro s hs
      have hd := hdamp s (lt_of_lt_of_le zero_lt_one hs.1)
      have hd' := mul_le_mul_of_nonneg_left hd hp.le
      field_simp [hp.ne'] at hd'
      nlinarith
    have hgr := le_gronwallBound_of_liminf_deriv_right_le
      (f := E) (f' := fun s => deriv E s)
      (δ := E 1) (K := -p) (ε := p * K) (a := 1) (b := t)
      hcont
      (fun s hs r hr => by
        have hsder : HasDerivWithinAt E (deriv E s) (Set.Ici s) s :=
          (hderiv s (lt_of_lt_of_le zero_lt_one hs.1)).hasDerivWithinAt
        exact hsder.liminf_right_slope_le hr)
      (le_refl (E 1)) hbound t ⟨ht, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hp.ne')] at hgr
    calc
      E t ≤ E 1 * Real.exp (-p * (t - 1)) +
          (p * K) / (-p) * (Real.exp (-p * (t - 1)) - 1) := hgr
      _ = K + (E 1 - K) * Real.exp (-p * (t - 1)) := by
        field_simp [hp.ne']
        ring
  let B : ℝ := |E 1 - K|
  have hlin : Tendsto (fun t : ℝ => -p * (t - 1)) atTop atBot := by
    have hbase : Tendsto (fun t : ℝ => (-p) * t + p) atTop atBot :=
      tendsto_atBot_add_const_right _ p
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
    convert hbase using 1
    funext t
    ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (-p * (t - 1)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hdecay : Tendsto
      (fun t : ℝ => B * Real.exp (-p * (t - 1))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hexp
  have hevlt : ∀ᶠ t : ℝ in atTop,
      B * Real.exp (-p * (t - 1)) < 1 :=
    (tendsto_order.1 hdecay).2 1 zero_lt_one
  filter_upwards [hevlt, eventually_ge_atTop (1 : ℝ)] with t hsmall ht
  have hmul :
      (E 1 - K) * Real.exp (-p * (t - 1)) ≤
        B * Real.exp (-p * (t - 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self (E 1 - K))
      (Real.exp_pos _).le
  exact (hpoint t ht).trans (by linarith)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
lemma chiBeta_denom_pos (p : CM2Params) :
    0 < max (2 : ℝ) (p.γ * (p.N : ℝ)) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
lemma chiBeta_pos_of_one_le_beta (p : CM2Params) (hβ : 1 ≤ p.β) :
    0 < chiBeta p := by
  unfold chiBeta
  have hnum : 0 < 2 * (2 * p.β - 1) := by nlinarith
  exact div_pos hnum (chiBeta_denom_pos p)
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
/-- On the concrete unit interval, an eventual pointwise lower bound implies
the abstract `EventuallyLowerBound` statement because `infValue` is the
greatest lower bound of the range. -/
theorem intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower
    {u : ℝ → Chemotaxis.IntervalDomain.intervalDomain.Point → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (hpoint :
      ∀ᶠ t in atTop,
        ∀ x : Chemotaxis.IntervalDomain.intervalDomain.Point, delta ≤ u t x) :
    EventuallyLowerBound Chemotaxis.IntervalDomain.intervalDomain u delta := by
  refine ⟨hdelta, ?_⟩
  filter_upwards [hpoint] with t ht
  change delta ≤ sInf (Set.range (u t))
  refine le_csInf ?_ ?_
  · let x0 : Chemotaxis.IntervalDomain.intervalDomain.Point :=
      ⟨0, by
        exact ⟨le_rfl, by norm_num⟩⟩
    exact ⟨u t x0, ⟨x0, rfl⟩⟩
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ht x
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.CosineParsevalTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Filter Topology Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
theorem liminf_ge_of_eventuallyLowerBound
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (hcobdd : IsCoboundedUnder GE.ge atTop (fun t => D.infValue (u t)))
    (h : EventuallyLowerBound D u δ) :
    δ ≤ Filter.liminf (fun t => D.infValue (u t)) atTop :=
  Filter.le_liminf_of_le (hf := hcobdd) (h := h.2)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem lpEnergy_eq_lift_power_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy q u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ q := by
  rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)]
  rfl
theorem lpEnergy_hasDerivAt_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun s => intervalDomainLpEnergy q u s)
      (deriv (fun s => intervalDomainLpEnergy q u s) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[nhds t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  exact (heq.hasDerivAt_iff.mpr hpow).differentiableAt.hasDerivAt
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
/-- The printed critical threshold leaves a nonempty interval of admissible
seed exponents above the Corollary 2.1 threshold. -/
theorem exists_critical_seed_exponent
    (p : CM2Params) (hbeta : 1 ≤ p.β)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧
        pExp < (2 * p.β - 1) / p.χ₀ := by
  let eta : ℝ := 2 * p.β - 1
  let q : ℝ := p.γ * (p.N : ℝ)
  let d : ℝ := max 2 q
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos p.hγ (by exact_mod_cast p.hN)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hthreshold' : p.χ₀ < 2 * eta / d := by
    simpa [chiBeta, eta, q, d] using hthreshold
  have hchid : p.χ₀ * d < 2 * eta :=
    (lt_div_iff₀ hd).mp hthreshold'
  have hdhalf : d / 2 < eta / p.χ₀ := by
    rw [div_lt_div_iff₀ (by norm_num) hchi]
    nlinarith
  have hmaxeq : d / 2 = max 1 (q / 2) := by
    by_cases hq2 : q ≤ 2
    · have hdEq : d = 2 := by simp [d, max_eq_left hq2]
      have hqhalf : q / 2 ≤ 1 := by linarith
      rw [hdEq, max_eq_left hqhalf]
      norm_num
    · have h2q : 2 ≤ q := (lt_of_not_ge hq2).le
      have hdEq : d = q := by simp [d, max_eq_right h2q]
      have hqhalf : 1 ≤ q / 2 := by linarith
      rw [hdEq, max_eq_right hqhalf]
  let lower : ℝ := max 1 (q / 2)
  let upper : ℝ := eta / p.χ₀
  let pExp : ℝ := (lower + upper) / 2
  have hlu : lower < upper := by
    dsimp [lower, upper]
    rw [← hmaxeq]
    exact hdhalf
  refine ⟨pExp, ?_, ?_⟩
  · dsimp [pExp]
    dsimp [lower, q]
    linarith
  · dsimp [pExp]
    dsimp [upper, eta]
    dsimp [lower, q] at hlu
    linarith
/-- At `m = 1`, a faithful classical solution is a classical solution for the
legacy linear-flux interval domain. -/
theorem classicalSolution_intervalDomain_of_m_eq_one
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : p.m = 1)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    IsPaper2ClassicalSolution intervalDomain p T u v := by
  have hsimpa := hsol;
  simp only [IsPaper2ClassicalSolution, intervalDomainM, mem_Ioo, unitInterval.coe_pos,
             unitInterval.coe_lt_one, intervalDomainChemotaxisDivM, hm, Real.rpow_one,
               Icc.coe_eq_zero, Icc.coe_eq_one, intervalDomain,
                 intervalDomainChemotaxisDiv] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
noncomputable section
/-- Global legacy solutions transfer to the faithful domain on `m=1`. -/
theorem isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomain p u v) :
    Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomainM p u v := by
  intro T hT
  exact isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm (hglobal T hT)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.TimeShift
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
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- A faithful `intervalDomainM` solution in the `m = 1` branch can be read as
a solution of the legacy linear-flux domain.  All non-PDE fields of the two
domain records are definitionally identical. -/
theorem positiveGlobalBoundedSolution_intervalDomain_of_M_m_one
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    PositiveGlobalBoundedSolution intervalDomain p u v := by
  rcases hsol with ⟨hglobal, hbdd, hposInside⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have hM := hglobal T hT
    exact Chemotaxis.Paper2.IntervalDomainM.classicalSolution_intervalDomain_of_m_eq_one
      hm hM
  · exact hbdd
  · intro t x ht hx
    exact hposInside t x ht hx
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
/-- For a classical interval solution, the concrete sup norm controls the
closed-interval lift pointwise. -/
theorem intervalDomainLift_le_supNorm_of_classical
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (u τ) x ≤ intervalDomain.supNorm (u τ) := by
  have hbdd :
      BddAbove (Set.range (fun y : intervalDomainPoint => |u τ y|)) :=
    Chemotaxis.Paper2.classicalSolution_u_range_bddAbove hsol hτ
  have habs :
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤ intervalDomain.supNorm (u τ) := by
    change
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤
        intervalDomainSupNorm (u τ)
    unfold intervalDomainSupNorm
    exact le_csSup hbdd ⟨(⟨x, hx⟩ : intervalDomainPoint), rfl⟩
  have hlift :
      intervalDomainLift (u τ) x = u τ (⟨x, hx⟩ : intervalDomainPoint) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact (le_abs_self _).trans habs
end Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
end
end

section
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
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
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainM
namespace Chemotaxis.Paper3
noncomputable section
/-- The critical threshold supplies a seed exponent and an orbit-independent
eventual `L^p` bound on every physical-mass bounded global orbit. -/
theorem exists_minimal_eventual_lp_power_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ pExp C : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧ 0 ≤ C ∧
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop,
          intervalDomain.integral (fun x => (u t x) ^ pExp) ≤ C := by
  obtain ⟨pExp, hpLower, hpUpper⟩ :=
    exists_critical_seed_exponent p hbeta hchi hthreshold
  have hp : 1 < pExp := lt_of_le_of_lt (le_max_left _ _) hpLower
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hupper : p.χ₀ < (2 * p.β - 1) / pExp := by
    rw [lt_div_iff₀ hp0]
    have hmul := (lt_div_iff₀ hchi).mp hpUpper
    nlinarith
  obtain ⟨K, hK, hdamp⟩ := exists_minimal_critical_lp_damping_constant
    p hm ha0 hb0 hbeta hchi hp hupper huStar
  refine ⟨pExp, K + 1, hpLower, by linarith, ?_⟩
  intro u v huv hmass
  have hglobalM : IsPaper2GlobalClassicalSolution intervalDomainM p u v :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one p hm huv.1
  have hderiv : ∀ t, 0 < t →
      HasDerivAt (fun τ => intervalDomainLpEnergy pExp u τ)
        (deriv (fun τ => intervalDomainLpEnergy pExp u τ) t) t := by
    intro t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact lpEnergy_hasDerivAt_of_solution (hglobalM.classical hT) ht htT
  have hev := eventually_le_add_one_of_linear_damping hp0 hderiv
    (hdamp u v huv hmass)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht hTpos
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  have heq : intervalDomainLpEnergy pExp u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp :=
    lpEnergy_eq_lift_power_of_solution
      (q := pExp) (hglobalM.classical hH) hTpos htH
  have hdomain : intervalDomain.integral (fun x => (u t x) ^ pExp) =
      intervalDomainLpEnergy pExp u t := by
    rw [heq]
    exact intervalDomain_integral_rpow_eq_lift_integral
  rw [hdomain]
  exact ht
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
namespace Chemotaxis.Paper3
noncomputable section
/-- The minimal critical threshold produces a power strictly above `γ` and a
positive orbit-independent eventual bound at that power. -/
theorem exists_minimal_eventual_high_lp_power_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ P C : ℝ, max 1 p.γ < P ∧ 0 < C ∧
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop,
          intervalDomain.integral (fun x => (u t x) ^ P) ≤ C := by
  obtain ⟨p0, C0, hp0, hC0, hseedEventual⟩ :=
    exists_minimal_eventual_lp_power_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  let P : ℝ := p0 + p.γ
  have hp0one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hp0P : p0 ≤ P := by dsimp [P]; linarith [p.hγ]
  have hP : max 1 p.γ < P := by
    apply max_lt
    · dsimp [P]
      linarith [p.hγ]
    · dsimp [P]
      linarith [hp0one]
  obtain ⟨D, hdamp⟩ := exists_uniform_critical_bootstrap_damping
    p hm hbeta hp0 hp0P
  let C : ℝ := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right D 0]
  refine ⟨P, C, hP, hC, ?_⟩
  intro u v huv hmass
  have hseedEv := hseedEventual u v huv hmass
  rcases eventually_atTop.1 hseedEv with ⟨threshold, hthresholdSeed⟩
  let tau : ℝ := max threshold 1
  have htau : 0 < tau :=
    lt_of_lt_of_le zero_lt_one (le_max_right threshold 1)
  have hthresholdTau : threshold ≤ tau := le_max_left _ _
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal : IsPaper2GlobalClassicalSolution intervalDomain p us vs := by
    exact intervalDomain_globalClassicalSolution_timeShift huv.1 htau
  have hshiftGlobalM : IsPaper2GlobalClassicalSolution intervalDomainM p us vs :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
      p hm hshiftGlobal
  have hseedShift : ∀ s, 0 < s →
      intervalDomainM.integral (fun x => (us s x) ^ p0) ≤ C0 := by
    intro s hs
    have horig : threshold ≤ s + tau := by linarith
    simpa [us, intervalDomainM, intervalDomain] using
      hthresholdSeed (s + tau) horig
  have hdampShift : ∀ s, 0 < s →
      (1 / P) * deriv (fun r => intervalDomainLpEnergy P us r) s +
        intervalDomainLpEnergy P us s ≤ max D 0 := by
    intro s hs
    exact (hdamp us vs hshiftGlobalM hseedShift s hs).trans
      (le_max_left D 0)
  have hPpos : 0 < P := lt_trans zero_lt_one
    (lt_of_le_of_lt (le_max_left _ _) hP)
  have hderiv : ∀ s, 0 < s →
      HasDerivAt (fun r => intervalDomainLpEnergy P us r)
        (deriv (fun r => intervalDomainLpEnergy P us r) s) s := by
    intro s hs
    let H : ℝ := s + 1
    have hH : 0 < H := by dsimp [H]; linarith
    have hsH : s < H := by dsimp [H]; linarith
    exact lpEnergy_hasDerivAt_of_solution
      (q := P) (hshiftGlobalM.classical hH) hs hsH
  have henergyEv := eventually_le_add_one_of_linear_damping
    hPpos hderiv hdampShift
  have hpowerShift : ∀ᶠ s : ℝ in atTop,
      intervalDomain.integral (fun x => (us s x) ^ P) ≤ C := by
    filter_upwards [henergyEv, eventually_gt_atTop (0 : ℝ)] with s hs hspos
    let H : ℝ := s + 1
    have hH : 0 < H := by dsimp [H]; linarith
    have hsH : s < H := by dsimp [H]; linarith
    have heq : intervalDomainLpEnergy P us s =
        ∫ x in (0 : ℝ)..1, intervalDomainLift (us s) x ^ P :=
      lpEnergy_eq_lift_power_of_solution
        (q := P) (hshiftGlobalM.classical hH) hspos hsH
    have hdomain : intervalDomain.integral (fun x => (us s x) ^ P) =
        intervalDomainLpEnergy P us s := by
      rw [heq]
      exact intervalDomain_integral_rpow_eq_lift_integral
    simpa [C, hdomain] using hs
  rcases eventually_atTop.1 hpowerShift with ⟨shiftThreshold, hshiftThreshold⟩
  apply eventually_atTop.2
  refine ⟨shiftThreshold + tau, ?_⟩
  intro t ht
  let s : ℝ := t - tau
  have hs : shiftThreshold ≤ s := by dsimp [s]; linarith
  have hbound := hshiftThreshold s hs
  have htime : s + tau = t := by dsimp [s]; ring
  simpa [us, htime] using hbound
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
namespace Chemotaxis.Paper3
noncomputable section
/-- Under the critical small-sensitivity condition, a physical-mass minimal
orbit eventually satisfies one supremum bound chosen before the orbit. -/
theorem exists_minimal_eventual_uniform_upper_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ uBar > 0,
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar := by
  obtain ⟨P, C, hP, hC, hpowerEventual⟩ :=
    exists_minimal_eventual_high_lp_power_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  have hPone : 1 < P := lt_of_le_of_lt (le_max_left _ _) hP
  have hγP : p.γ ≤ P :=
    (le_max_right (1 : ℝ) p.γ).trans (le_of_lt hP)
  let w : ℝ := 1 / 2
  have hw : 0 < w := by norm_num [w]
  have hw1 : w ≤ 1 := by norm_num [w]
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant P *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
          (w ^ (1 - conjugateLpLinftyTheta P) /
            (1 - conjugateLpLinftyTheta P))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  let uBar : ℝ := max 1 R
  have huBar : 0 < uBar :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  refine ⟨uBar, huBar, ?_⟩
  intro u v huv hmass
  have hpowerEv := hpowerEventual u v huv hmass
  rcases eventually_atTop.1 hpowerEv with ⟨threshold, hthreshold⟩
  let tau : ℝ := max threshold 1
  have htau : 0 < tau :=
    lt_of_lt_of_le zero_lt_one (le_max_right threshold 1)
  have hthresholdTau : threshold ≤ tau := le_max_left _ _
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal : IsPaper2GlobalClassicalSolution intervalDomain p us vs := by
    exact intervalDomain_globalClassicalSolution_timeShift huv.1 htau
  have hshiftGlobalM : IsPaper2GlobalClassicalSolution intervalDomainM p us vs :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
      p hm hshiftGlobal
  have hpowerShift : ∀ s, 0 < s →
      intervalDomainM.integral (fun z => (us s z) ^ P) ≤ C := by
    intro s hs
    have horig : threshold ≤ s + tau := by linarith
    simpa [us, intervalDomainM, intervalDomain] using
      hthreshold (s + tau) horig
  have hshiftSup : ∀ s, 2 * w ≤ s → intervalDomainSupNorm (us s) ≤ R := by
    intro s hs
    let T : ℝ := s + 1
    let a : ℝ := s - w
    have hT : 0 < T := by dsimp [T]; linarith [hw]
    have ha : 0 < a := by dsimp [a]; linarith [hw]
    have hahT : a + w < T := by dsimp [a, T]; linarith
    have hsol : IsPaper2ClassicalSolution intervalDomainM p T us vs :=
      hshiftGlobalM.classical hT
    have hpowerT : ∀ r, 0 < r → r < T →
        intervalDomainM.integral (fun z => (us r z) ^ P) ≤ C :=
      fun r hr _ => hpowerShift r hr
    unfold intervalDomainSupNorm
    apply csSup_le
    · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      exact ⟨|us s x₀|, ⟨x₀, rfl⟩⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    change |us s x| ≤ R
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith [hw]) hs
    have hsT : s < T := by dsimp [T]; linarith
    rw [abs_of_pos (u_pos hsol hs0 hsT x)]
    have hslice := solutionSlice_le_of_restart_affine_lp
      hsol ha hw.le hahT hm hPone hγP hpowerT hw le_rfl hw1 x.property
    have heq : intervalDomainLift (us (a + w)) x.1 = us s x := by
      dsimp [a]
      simp [intervalDomainLift]
    rw [← heq]
    simpa [R] using hslice
  apply eventually_atTop.2
  refine ⟨2 * w + tau, ?_⟩
  intro t ht
  let s : ℝ := t - tau
  have hs : 2 * w ≤ s := by dsimp [s]; linarith
  have hbound := hshiftSup s hs
  have htime : s + tau = t := by dsimp [s]; ring
  change intervalDomainSupNorm (u t) ≤ uBar
  calc
    intervalDomainSupNorm (u t) = intervalDomainSupNorm (us s) := by
      simp [us, htime]
    _ ≤ R := hbound
    _ ≤ uBar := le_max_right 1 R
end
end Chemotaxis.Paper3
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
theorem intervalMinimalSignalLower_pos
    (p : CM2Params) {uStar M : ℝ}
    (huStar : 0 < uStar) (hM : 0 < M) :
    0 < intervalMinimalSignalLower p uStar M := by
  have hmoment : 0 < intervalMinimalPowerMassLower p uStar M := by
    unfold intervalMinimalPowerMassLower
    split_ifs
    · exact mul_pos huStar (Real.rpow_pos_of_pos hM _)
    · exact Real.rpow_pos_of_pos huStar p.γ
  exact mul_pos
    (mul_pos (unitIntervalResolverMassGapConstant_pos p) p.hν) hmoment
/-- The two concrete constants needed by the minimal stability thresholds are
chosen before the orbit.  Every physical-mass bounded global orbit eventually
obeys both the corresponding `u` upper bound and `v` lower bound. -/
theorem exists_minimal_eventual_upper_and_signal_lower
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ uBar > 0, ∃ vLower > 0,
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
          (∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar) ∧
          (∀ᶠ t : ℝ in atTop,
            ∀ x : intervalDomainPoint, vLower ≤ v t x) := by
  obtain ⟨uBar, huBar, hupperAll⟩ :=
    exists_minimal_eventual_uniform_upper_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  let vLower : ℝ := intervalMinimalSignalLower p uStar uBar
  have hvLower : 0 < vLower := by
    simpa [vLower] using intervalMinimalSignalLower_pos p huStar huBar
  refine ⟨uBar, huBar, vLower, hvLower, ?_⟩
  intro u v huv hmass
  have hupperEv := hupperAll u v huv hmass
  refine ⟨hupperEv, ?_⟩
  filter_upwards [hupperEv, eventually_gt_atTop (0 : ℝ)] with t hupperT ht
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomain p T u v :=
    huv.1.classical hT
  have htmem : t ∈ Ioo (0 : ℝ) T := ⟨ht, htT⟩
  have hpointUpper : ∀ z : intervalDomainPoint, u t z ≤ uBar := by
    intro z
    have hz :=
      IntervalChiNegH1PhysicalResolverSupBounds.intervalDomainLift_le_supNorm_of_classical
        hsol htmem z.property
    have hz' : u t z ≤ intervalDomain.supNorm (u t) := by
      simpa [intervalDomainLift, z.property] using hz
    exact hz'.trans hupperT
  have hmassT : intervalDomain.integral (u t) = uStar := by
    simpa [HasEquilibriumMassOnPositiveTimes, intervalDomain] using
      hmass t ht
  have hsignal := intervalDomain_solution_signal_lower_of_mass_upper
    p hsol htmem huBar hmassT hpointUpper
  intro x
  have hx := hsignal x.1 x.property
  simpa [vLower, intervalDomainLift, x.property] using hx
/-- In the preliminary small-sensitivity regime, the canonical constants are
the output of the genuine interval upper/floor producer. -/
theorem intervalDomainMinimalEventualBoxConstants_spec
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    IntervalDomainMinimalEventualBox p uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2 := by
  have hex : ∃ c : ℝ × ℝ,
      IntervalDomainMinimalEventualBox p uStar c.1 c.2 := by
    obtain ⟨uBar, huBar, vLower, hvLower, hbox⟩ :=
      exists_minimal_eventual_upper_and_signal_lower
        p hm ha0 hb0 hbeta hchi hthreshold huStar
    exact ⟨(uBar, vLower), huBar, hvLower, hbox⟩
  rw [intervalDomainMinimalEventualBoxConstants]
  simp only [dif_pos hex]
  exact Classical.choose_spec hex
end
end Chemotaxis.Paper3
end

open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds (intervalDomainLift_le_supNorm_of_classical) in

theorem solution
    (p : CM2Params) :
    Theorem_2_1_part4_physicalMass intervalDomainM p
      (intervalDomainMPhysicalPart4Constants p) := by
  intro ha hb hm hβ hχ₀ hχ uStar huStar u v hsolM hmassM
  have hχβpos : 0 < chiBeta p := chiBeta_pos_of_one_le_beta p hβ
  have hχβ : p.χ₀ < chiBeta p := by
    have hhalf : p.χ₀ < chiBeta p / 2 :=
      lt_of_lt_of_le hχ (min_le_left _ _)
    linarith
  have hsol : PositiveGlobalBoundedSolution intervalDomain p u v :=
    positiveGlobalBoundedSolution_intervalDomain_of_M_m_one hm hsolM
  have hmass :
      HasEquilibriumMassOnPositiveTimes intervalDomain u uStar := by
    simpa [HasEquilibriumMassOnPositiveTimes, intervalDomain, intervalDomainM]
      using hmassM
  let uBar : ℝ := (intervalDomainMinimalEventualBoxConstants p uStar).1
  have hbox := intervalDomainMinimalEventualBoxConstants_spec
    p hm ha hb hβ hχ₀ hχβ huStar
  have huBar : 0 < uBar := by
    simpa [uBar] using hbox.1
  have hupper :
      ∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar := by
    simpa [uBar] using (hbox.2.2 u v hsol hmass).1
  have hpoint :
      ∀ᶠ t : ℝ in atTop,
        ∀ x : intervalDomain.Point,
          intervalMinimalSignalLower p uStar uBar ≤ v t x := by
    filter_upwards [hupper, eventually_gt_atTop (0 : ℝ)] with t hupperT ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    have hclass : IsPaper2ClassicalSolution intervalDomain p T u v :=
      hsol.1.classical hT
    have htmem : t ∈ Ioo (0 : ℝ) T := ⟨ht, htT⟩
    have hpointUpper : ∀ z : intervalDomainPoint, u t z ≤ uBar := by
      intro z
      have hz :=
        intervalDomainLift_le_supNorm_of_classical
          hclass htmem z.property
      have hz' : u t z ≤ intervalDomain.supNorm (u t) := by
        simpa [intervalDomainLift, z.property] using hz
      exact hz'.trans hupperT
    have hmassT : intervalDomain.integral (u t) = uStar := by
      simpa [HasEquilibriumMassOnPositiveTimes, intervalDomain] using hmass t ht
    have hsignal := intervalDomain_solution_signal_lower_of_mass_upper
      p hclass htmem huBar hmassT hpointUpper
    intro x
    have hx := hsignal x.1 x.property
    have hsimpa := hx;
    simp only [intervalDomainLift, mem_Icc, intervalDomain_point_zero_le,
               intervalDomain_point_le_one, and_self, ↓reduceDIte, ge_iff_le] at hsimpa ⊢;
               exact hsimpa
  have hdelta : 0 < intervalMinimalSignalLower p uStar uBar :=
    intervalMinimalSignalLower_pos p huStar huBar
  have heventual :
      EventuallyLowerBound intervalDomain v
        (intervalMinimalSignalLower p uStar uBar) :=
    intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower
      hdelta hpoint
  have hliminf :
      intervalMinimalSignalLower p uStar uBar ≤
        liminfInfValue intervalDomain v := by
    simpa [liminfInfValue] using
      liminf_ge_of_eventuallyLowerBound
        (intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
          hsol)
        heventual
  have hliminfM :
      intervalMinimalSignalLower p uStar uBar ≤
        liminfInfValue intervalDomainM v := by
    simpa [liminfInfValue, intervalDomain, intervalDomainM] using hliminf
  simpa [intervalDomainMPhysicalPart4Constants, uBar,
    intervalMinimalSignalLower, intervalMinimalPowerMassLower,
    minimalVLowerFormula, mul_assoc] using hliminfM

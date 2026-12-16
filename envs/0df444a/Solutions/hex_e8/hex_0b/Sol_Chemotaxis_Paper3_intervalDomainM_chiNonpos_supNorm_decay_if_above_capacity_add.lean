-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:18.618295+00:00
-- url     : https://prove2.me/submissions/75d40162-6a94-436d-8547-1c438fd61527

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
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
import Theorems.hex_0d.hex_a1.Thm_Chemotaxis_MaxPrincipleAtoms_sliceMax_dini_of_argmax_bound
import Theorems.hex_7c.hex_ae.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_left_M
import Theorems.hex_0c.hex_4a.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_right_M
import Theorems.hex_3b.hex_8d.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_interior_max_point_of_solution_M
import Theorems.hex_17.hex_35.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_lemma31_above_capacity_M

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The spatial maximum is attained and bounds slices from above. -/
theorem sliceMax_isMaxOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sSup (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hF (t, x) ⟨ht, hx⟩).comp
      (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sSup_mem hne
  exact ⟨x, hx, hxeq⟩
/-- **Continuity of the maximum trajectory** on a compact slab. -/
theorem sliceMax_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sSup (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sSup (F r' '' Set.Icc (0:ℝ) 1)
        ≤ sSup (F r '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMax_isMaxOn hr' hF
    have hbdd : BddAbove (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddAbove
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : F r x' ≤ sSup (F r '' Set.Icc (0:ℝ) 1) := le_csSup hbdd hmem
    have h2 : dist (F r' x') (F r x') < ε / 2 := by
      have := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg, dist_comm]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r' x' ≤ F r x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey t s ht hs (by rwa [dist_comm])
  have hbwd := hkey s t hs ht hst
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.IntervalDomain
/-- For a nonnegative profile the abstract sup-norm equals the spatial `sSup`
of the lift over `[0,1]`. -/
theorem supNorm_eq_sSup_lift_image {f : intervalDomainPoint → ℝ}
    (hf : ∀ p, 0 ≤ f p) :
    intervalDomainSupNorm f
      = sSup ((fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1) := by
  have hset : Set.range (fun x : intervalDomainPoint => |f x|)
      = (fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1 := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, by simp [intervalDomainLift, abs_of_nonneg (hf q)]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [intervalDomainLift, hx, abs_of_nonneg (hf ⟨x, hx⟩)]⟩
  rw [intervalDomainSupNorm, hset]
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
/-- Reaction-only slope bound at every spatial maximum. -/
theorem max_point_slope_bound_M
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · exact interior_max_point_of_solution_M hχ hsol ht0 htT
        ⟨h0, h1⟩ hmax
    · have hx11 : x.1 = 1 := h1
      have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
          intervalDomainLift (u t) 1 := by
        intro y
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift, dif_pos
            (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
              ⟨zero_le_one, le_rfl⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        rw [hlift1]
        unfold intervalDomainLift
        split_ifs with hy
        · exact hmax ⟨y, hy⟩
        · exact (hsol.u_pos_prime ht0 htT (x := x)).le
      have hb := boundary_max_point_right_M hχ hsol ht0 htT hmaxlift
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift, dif_pos
          (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨zero_le_one, le_rfl⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := h0.symm
    have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
        intervalDomainLift (u t) 0 := by
      intro y
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift, dif_pos
          (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨le_rfl, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      rw [hlift0]
      unfold intervalDomainLift
      split_ifs with hy
      · exact hmax ⟨y, hy⟩
      · exact (hsol.u_pos_prime ht0 htT (x := x)).le
    have hb := boundary_max_point_left_M hχ hsol ht0 htT hmaxlift
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
          ⟨le_rfl, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
namespace Chemotaxis.Paper3
noncomputable section
/-- Faithful `u^m` copy of the supremum-norm Gronwall window bound.  The proof
is kinematic (regularity only); the flux never enters. -/
theorem intervalDomainM_supNorm_gronwall_on_window
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {a b K : ℝ} (hab : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T)
    (hmaxSlope : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs =
          sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => intervalDomainLift (u r) xs) s ≤
        K * sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    (ht : t₁ ≤ t₂) :
    intervalDomainM.supNorm (u t₂) ≤
      intervalDomainM.supNorm (u t₁) * Real.exp (K * (t₂ - t₁)) := by
  obtain ⟨_, hTimeReg, _, _, _, hdF6, hSol7⟩ := hsol.regularity
  let F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y
  let M : ℝ → ℝ := fun t => intervalDomainM.supNorm (u t)
  have hFab : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hSol7.1.mono (Set.prod_mono hab (le_refl _))
  have hsupeq : ∀ s ∈ Set.Icc a b,
      M s = sSup (F s '' Set.Icc (0 : ℝ) 1) := by
    intro s hs
    exact supNorm_eq_sSup_lift_image
      (fun q => (hsol.u_pos_prime (hab hs).1 (hab hs).2).le)
  have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b) := by
    intro y hy
    have hmaps : Set.MapsTo (fun r => (r, y)) (Set.Icc a b)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := fun w hw => ⟨hw, hy⟩
    exact hFab.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s := by
    intro y hy s hs
    have hsInt : s ∈ Set.Ioo (0 : ℝ) T := hab (Set.Ioo_subset_Icc_self hs)
    have hfun : (fun r => F r y) = fun r => u r ⟨y, hy⟩ := by
      funext r
      change intervalDomainLift (u r) y = u r ⟨y, hy⟩
      rw [intervalDomainLift, dif_pos hy]
    rw [hfun]
    exact ((hTimeReg ⟨y, hy⟩ s hsInt).1.1).hasDerivAt
  have hdFc : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hdF6.1.mono (Set.prod_mono hab (le_refl _))
  have hbnd : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sSup (F s '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => F r xs) s ≤ K * sSup (F s '' Set.Icc (0 : ℝ) 1) := by
    simpa [F] using hmaxSlope
  have hDini : ∀ x ∈ Set.Ico a b, ∀ r : ℝ, K * M x < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (M z - M x) < r := by
    intro x hx r hr
    have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hdini := sliceMax_dini_of_argmax_bound (Kp := K)
      hFab hslice_cont hslice_diff (sliceMax_continuousOn hFab) hdFc hbnd
      x hx r (by rwa [← hsupeq x hxIcc])
    have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x), z ∈ Set.Icc a b := by
      have hmem : Set.Ioo x b ∈ nhdsWithin x (Set.Ioi x) := by
        rw [← Set.Ioi_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
      filter_upwards [hmem] with z hz
      exact ⟨le_trans hx.1 hz.1.le, hz.2.le⟩
    refine (hdini.and_eventually hev).mono ?_
    rintro z ⟨hzlt, hzmem⟩
    rwa [← hsupeq z hzmem, ← hsupeq x hxIcc] at hzlt
  have hcontM : ContinuousOn M (Set.Icc a b) :=
    (sliceMax_continuousOn hFab).congr hsupeq
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc a b := fun s hs =>
    ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun s => K * M s)
    (δ := M t₁) (K := K) (ε := 0) (a := t₁) (b := t₂)
    (hcontM.mono hsub)
    (by
      intro x hx r hr
      exact hDini x ⟨le_trans ht₁.1 hx.1, lt_of_lt_of_le hx.2 ht₂.2⟩ r hr)
    (le_refl _) (by intro x _; simp)
  have hbound := hgron t₂ (Set.right_mem_Icc.mpr ht)
  simpa [M, gronwallBound_ε0] using hbound
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t)
    (habove : (p.a / p.b) ^ (1 / p.α) + ε <
      intervalDomainM.supNorm (u t)) :
    intervalDomainM.supNorm (u t) ≤
      intervalDomainM.supNorm (u 1) *
        Real.exp ((p.a - p.b *
          (((p.a / p.b) ^ (1 / p.α) + ε) ^ p.α)) * (t - 1)) := by
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let K : ℝ := p.a - p.b * ((c + ε) ^ p.α)
  let H : ℝ := t + 1
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  have hsol := huv.classical H hH
  have hcAbove : c < intervalDomainM.supNorm (u t) := by
    dsimp [c]; linarith
  have hmono := lemma31_above_capacity_M
    p hχ ha hb hH hsol htpos htH hcAbove
  have hab : Set.Icc (1 : ℝ) t ⊆ Set.Ioo (0 : ℝ) H := by
    intro s hs
    exact ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 htH⟩
  have hmaxSlope : ∀ s ∈ Set.Icc (1 : ℝ) t,
      ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs =
          sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => intervalDomainLift (u r) xs) s ≤
        K * sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
    intro s hs xs hxs hargmax
    have hsmem : s ∈ Set.Ioo (0 : ℝ) H := hab hs
    have hcontU : ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 s hsmem).1.1).continuousOn
    have hbdd : BddAbove
        (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hcontU).bddAbove
    have hmax : ∀ y, u s y ≤ u s ⟨xs, hxs⟩ := by
      intro y
      have huy : u s y = intervalDomainLift (u s) y.1 := by
        rw [intervalDomainLift,
          dif_pos (show (y.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from y.2)]
      have huxs : u s ⟨xs, hxs⟩ = intervalDomainLift (u s) xs := by
        rw [intervalDomainLift, dif_pos hxs]
      rw [huy, huxs, hargmax]
      exact le_csSup hbdd (Set.mem_image_of_mem _ y.2)
    have hslope := max_point_slope_bound_M hχ hsol hsmem.1 hsmem.2 hmax
    have htd : intervalDomain.timeDeriv u s ⟨xs, hxs⟩ =
        deriv (fun r => intervalDomainLift (u r) xs) s := by
      change deriv (fun r => u r ⟨xs, hxs⟩) s =
        deriv (fun r => intervalDomainLift (u r) xs) s
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos hxs]
    rw [htd] at hslope
    have hsupeq : intervalDomainM.supNorm (u s) =
        sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
      supNorm_eq_sSup_lift_image
        (fun q => (hsol.u_pos_prime hsmem.1 hsmem.2).le)
    have hterminal : intervalDomainM.supNorm (u t) ≤
        intervalDomainM.supNorm (u s) := by
      exact hmono s ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩
        t ⟨htpos, le_refl _⟩ hs.2
    have hlevel : c + ε ≤ intervalDomainLift (u s) xs := by
      rw [hargmax, ← hsupeq]
      exact le_trans habove.le hterminal
    have hvalue_nonneg : 0 ≤ intervalDomainLift (u s) xs := by
      rw [intervalDomainLift, dif_pos hxs]
      exact (hsol.u_pos_prime hsmem.1 hsmem.2).le
    have hbase_nonneg : 0 ≤ c + ε := by
      have hratio : 0 ≤ p.a / p.b := div_nonneg ha.le hb.le
      have hc : 0 ≤ c := by dsimp [c]; exact Real.rpow_nonneg hratio _
      linarith
    have hpow : (c + ε) ^ p.α ≤
        (intervalDomainLift (u s) xs) ^ p.α :=
      Real.rpow_le_rpow hbase_nonneg hlevel p.hα.le
    have hcoef : p.a - p.b *
        (intervalDomainLift (u s) xs) ^ p.α ≤ K := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hpow hb.le]
    have hreact : intervalDomainLift (u s) xs *
        (p.a - p.b * (intervalDomainLift (u s) xs) ^ p.α) ≤
        K * intervalDomainLift (u s) xs := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoef hvalue_nonneg
    exact hslope.trans (by simpa [hargmax] using hreact)
  have hgron := intervalDomainM_supNorm_gronwall_on_window
    hsol hab hmaxSlope (t₁ := (1 : ℝ)) (t₂ := t)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simpa [K, c] using hgron

-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:10.749595+00:00
-- url     : https://prove2.me/submissions/90d5a0b5-c600-41f4-b740-be998194a3d2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Slice-minimum slope step.**  With `m t := sInf (F t '' [0,1])`, the
later-argmin comparison + Lagrange MVT give `m x − m z ≤ (x − z)·∂ₛF(ξ,x_z)`
for some interior `ξ` and argmin `x_z` at `z`. -/
theorem sliceMin_diff_le_slope
    {F : ℝ → ℝ → ℝ} {a b x z : ℝ}
    (hz : z ∈ Set.Icc a b) (hxIcc : x ∈ Set.Icc a b) (hxz : x < z)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc x z))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo x z,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s) :
    ∃ ξ ∈ Set.Ioo x z, ∃ xz ∈ Set.Icc (0:ℝ) 1,
      F z xz = sInf (F z '' Set.Icc (0:ℝ) 1) ∧
      sInf (F x '' Set.Icc (0:ℝ) 1) - sInf (F z '' Set.Icc (0:ℝ) 1)
        ≤ (x - z) * deriv (fun r => F r xz) ξ := by
  -- Argmin at `z`.
  obtain ⟨xz, hxz_mem, hFz_eq⟩ := sliceMin_isMinOn hz hF
  -- MVT for the time-slice at `xz` on `[x,z]`.
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun r => F r xz) (deriv (fun r => F r xz)) hxz
    (hslice_cont xz hxz_mem) (fun s hs => hslice_diff xz hxz_mem s hs)
  refine ⟨ξ, hξ_mem, xz, hxz_mem, hFz_eq, ?_⟩
  -- `m z = F z xz`; `m x ≤ F x xz`.
  have hmz : sInf (F z '' Set.Icc (0:ℝ) 1) = F z xz := hFz_eq.symm
  -- `F x '' [0,1]` is compact ⇒ bdd below.
  have hslice_x : ContinuousOn (F x) (Set.Icc (0:ℝ) 1) := by
    intro y hy
    have := hF (x, y) ⟨hxIcc, hy⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun w hw => ⟨hxIcc, hw⟩) : ContinuousWithinAt (fun w => F x w) _ y)
  have hbdd : BddBelow (F x '' Set.Icc (0:ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hslice_x).bddBelow
  have hmx_le : sInf (F x '' Set.Icc (0:ℝ) 1) ≤ F x xz :=
    csInf_le hbdd (Set.mem_image_of_mem _ hxz_mem)
  -- Convert the slope identity.
  have hslope : deriv (fun r => F r xz) ξ = (F z xz - F x xz) / (z - x) := hξ_eq
  have hzx_pos : 0 < z - x := by linarith
  have hdiff_eq : F x xz - F z xz = (x - z) * deriv (fun r => F r xz) ξ := by
    rw [hslope]
    field_simp
    ring
  calc sInf (F x '' Set.Icc (0:ℝ) 1) - sInf (F z '' Set.Icc (0:ℝ) 1)
      ≤ F x xz - F z xz := by rw [hmz]; linarith [hmx_le]
    _ = (x - z) * deriv (fun r => F r xz) ξ := hdiff_eq
end Chemotaxis.MinPersistenceAtoms
end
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
end
end Chemotaxis.Paper2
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
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
 theorem intervalDomain_range_eq_lift_image
    (f : intervalDomain.Point → ℝ) :
    Set.range f = intervalDomainLift f '' Set.Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, intervalDomainLift_coe_apply f x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (intervalDomainLift_apply_of_mem f hx).symm⟩
/-- The `sInf (range (u t))` spatial minimum used by the P3 Dini frontier is
the compact-slice infimum over `[0,1]`. -/
theorem intervalDomainSpatialMin_eq_lift_sInf
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainSpatialMin u t =
      sInf (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) := by
  unfold intervalDomainSpatialMin
  rw [intervalDomain_range_eq_lift_image]
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by
  intro t ht
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, hTime, _, _, _, hJDt, hField⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun s y => intervalDomainLift (u s) y
  have hslab : Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, y⟩ hsy
    exact ⟨⟨lt_of_lt_of_le htpos hsy.1.1, by linarith [hsy.1.2]⟩, hsy.2⟩
  have hdFc : ContinuousOn
      (Function.uncurry
        (fun s y => deriv (fun r => intervalDomainLift (u r) y) s))
      (Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hJDt.1.mono hslab
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdFc
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  refine isBoundedUnder_of_eventually_ge (a := -M) ?_
  filter_upwards [hev] with h hh
  have hh0 : 0 < h := hh.1
  have hhle : h ≤ 1 / 2 := hh.2.le
  have hFcont : ContinuousOn (Function.uncurry F)
      (Set.Icc t (t + h) ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hField.1.mono ?_
    rintro ⟨s, y⟩ hsy
    exact ⟨⟨lt_of_lt_of_le htpos hsy.1.1, by linarith [hsy.1.2, hh.2]⟩, hsy.2⟩
  have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc t (t + h)) := by
    intro y hy
    have hmaps : Set.MapsTo (fun r => (r, y)) (Set.Icc t (t + h))
        (Set.Icc t (t + h) ×ˢ Set.Icc (0 : ℝ) 1) := fun r hr => ⟨hr, hy⟩
    exact hFcont.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo t (t + h),
      HasDerivAt (fun r => F r y)
        (deriv (fun r => F r y) s) s := by
    intro y hy s hs
    have hsInt : s ∈ Set.Ioo (0 : ℝ) (t + 1) :=
      ⟨lt_trans htpos hs.1, by linarith [hs.2, hh.2]⟩
    have hfun : (fun r => F r y) = fun r => u r ⟨y, hy⟩ := by
      funext r
      simp only [F, intervalDomainLift]
      rw [dif_pos hy]
    rw [hfun]
    exact ((hTime ⟨y, hy⟩ s hsInt).1.1).hasDerivAt
  obtain ⟨ξ, hξ, xh, hxh, harg, hslope⟩ :=
    sliceMin_diff_le_slope (F := F) (a := t) (b := t + h)
      (x := t) (z := t + h)
      (by exact ⟨by linarith, le_rfl⟩) (by exact ⟨le_rfl, by linarith⟩)
      (by linarith) hFcont hslice_cont hslice_diff
  have hξK : (ξ, xh) ∈ Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hξ.1.le, by linarith [hξ.2, hhle]⟩, hxh⟩
  have hderiv_lb : -M ≤ deriv (fun r => F r xh) ξ := by
    have hb := hM (ξ, xh) hξK
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).1
  have hm_t := (intervalDomainSpatialMin_eq_lift_sInf u t).symm
  have hm_th := (intervalDomainSpatialMin_eq_lift_sInf u (t + h)).symm
  rw [← hm_t, ← hm_th]
  have : -M * h ≤
      sInf (F (t + h) '' Set.Icc (0 : ℝ) 1) -
        sInf (F t '' Set.Icc (0 : ℝ) 1) := by
    nlinarith [hslope, hderiv_lb, hh0]
  exact (le_div_iff₀ hh0).mpr this

-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendsto_strip_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:32:15.855834+00:00
-- url     : https://prove2.me/submissions/ad8eb5cc-ddc7-430e-b237-4fb80f48f497

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_a5.hex_80.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
import Theorems.hex_bd.hex_a4.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_strip_of_gradNorm_le
import Theorems.hex_a0.hex_47.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le
import Theorems.hex_53.hex_f0.Thm_FiniteEnergyPlane_tendsto_gradNorm_of_tendsto_fderiv
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem bps_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π} ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w ∧
      (∀ x : ℝ, w x ∈ e '' K ∧ w (x + π * Complex.I) ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π})
        (iteratedFDerivWithin ℝ m w {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}) atTop Q := by
  obtain ⟨hJa, -, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set s : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} with hs_def
  have hopen : IsOpen {z : ℂ | 0 < z.im ∧ z.im < π} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hHcn : ∀ z : ℂ, 0 < z.im → z.im < π → s ∈ 𝓝 z := fun z h1 h2 =>
    Filter.mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hs : Convex ℝ s := (convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le π)
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hmid : (0 : ℝ) < ((π / 2 : ℝ) * Complex.I).im ∧ ((π / 2 : ℝ) * Complex.I).im < π := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    constructor <;> linarith
  have hs' : (interior s).Nonempty :=
    ⟨_, mem_interior_iff_mem_nhds.2 (hHcn _ hmid.1 hmid.2)⟩
  have hHc : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hs'
  have hre : ∀ x : ℂ, x.re ≤ ‖x‖ := fun x => (le_abs_self _).trans (Complex.abs_re_le_norm x)
  -- uniform bounds, then extraction
  have hbnd := exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le H hH J hJ e ρ he K hK
    hKρ hK₀ v R hR hv hv₀ hhol hb C hgrad
  obtain ⟨φ, hφ, w, hwsm, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion hs hs' v R hR
      (fun k => (hv k).mono fun x hx => ⟨hx.1.1, hx.1.2, (hre x).trans_lt hx.2⟩) hbnd
  -- images in a compact set away from 0
  have hS : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H := by
    intro k x hx
    obtain ⟨z, hz, hzx⟩ := (hb k x hx).1
    rw [← hzx]
    exact he.2.2.1 (hKρ hz)
  obtain ⟨K', hK'c, hK'0, hK'⟩ := exists_isCompact_mapsTo_strip_of_gradNorm_le H hH v R
    (fun k => (hv k).of_le (by simp)) hv₀ hS C hgrad
  have hRφ : Tendsto (fun j => R (φ j)) atTop atTop := hR.comp hφ.tendsto_atTop
  -- uniform convergence of values and first derivatives
  have hU0 : ∀ Q ⊆ s, IsCompact Q → TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin0 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 0)
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h
  have hU1 : ∀ Q ⊆ s, IsCompact Q →
      TendstoUniformlyOn (fun j => fderivWithin ℝ (v (φ j)) s) (fderivWithin ℝ w s) atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 1)
    have key : ∀ f : ℂ → V 1, ∀ x ∈ Q, continuousMultilinearCurryFin1 ℝ ℂ (V 1)
        (iteratedFDerivWithin ℝ 1 f s x) = fderivWithin ℝ f s x := by
      intro f x hx
      ext y
      rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hHc x (hQ hx))]
      rfl
    exact (h.congr (Eventually.of_forall fun j x hx => key _ x hx)).congr_right
      fun x hx => key w x hx
  have hval : ∀ z : ℂ, z ∈ s → Tendsto (fun j => v (φ j) z) atTop (𝓝 (w z)) := by
    intro z hz
    have hzs : ({z} : Set ℂ) ⊆ s := Set.singleton_subset_iff.2 hz
    exact (hU0 _ hzs isCompact_singleton).tendsto_at rfl
  have hder : ∀ z : ℂ, 0 < z.im → z.im < π →
      Tendsto (fun j => fderiv ℝ (v (φ j)) z) atTop (𝓝 (fderiv ℝ w z)) := by
    intro z h1 h2
    have hzs : ({z} : Set ℂ) ⊆ s := Set.singleton_subset_iff.2 ⟨h1.le, h2.le⟩
    have := (hU1 _ hzs isCompact_singleton).tendsto_at (Set.mem_singleton z)
    simpa only [fderivWithin_of_mem_nhds (hHcn z h1 h2)] using this
  -- w does not vanish
  have hw0 : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0 := by
    intro z h1 h2
    have hev : ∀ᶠ j in atTop, v (φ j) z ∈ K' := by
      filter_upwards [hRφ.eventually_gt_atTop z.re] with j hj
      exact hK' _ ⟨h1, h2, hj⟩
    exact hK'0 (hK'c.isClosed.mem_of_tendsto (hval z ⟨h1, h2⟩) hev)
  have hwd : ∀ z : ℂ, 0 < z.im → z.im < π → DifferentiableAt ℝ w z := fun z h1 h2 =>
    (hwsm.differentiableOn (by simp) z ⟨h1.le, h2.le⟩).differentiableAt (hHcn z h1 h2)
  -- the edges
  have heK : IsClosed (e '' K) := (hK.image he.1.continuous).isClosed
  have hedge : ∀ x : ℝ, w x ∈ e '' K ∧ w (x + π * Complex.I) ∈ e '' K := by
    intro x
    have hev : ∀ᶠ j in atTop, v (φ j) x ∈ e '' K ∧ v (φ j) (x + π * Complex.I) ∈ e '' K :=
      (hRφ.eventually_gt_atTop x).mono fun j hj => hb _ x hj
    have hx1 : (x : ℂ) ∈ s := ⟨by simp, by simp [hpi.le]⟩
    have hx2 : (x + π * Complex.I : ℂ) ∈ s := ⟨by simp [hpi.le], by simp⟩
    exact ⟨heK.mem_of_tendsto (hval _ hx1) (hev.mono fun j hj => hj.1),
      heK.mem_of_tendsto (hval _ hx2) (hev.mono fun j hj => hj.2)⟩
  -- the gradient bound
  have hgw : ∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C := by
    intro z h1 h2
    have hfd : ∀ᶠ j in atTop, DifferentiableAt ℝ (v (φ j)) z :=
      (hRφ.eventually_gt_atTop z.re).mono fun j hj => (hhol _ z ⟨h1, h2, hj⟩).1
    have hlim := tendsto_gradNorm_of_tendsto_fderiv H hH (fun j => v (φ j)) w z hfd
      (hwd z h1 h2) (hw0 z h1.le h2.le) (hval z ⟨h1.le, h2.le⟩) (hder z h1 h2)
    exact le_of_tendsto hlim ((hRφ.eventually_gt_atTop z.re).mono fun j hj =>
      hgrad _ z h1 h2 hj)
  refine ⟨φ, hφ, w, hwsm, hw0, ?_, hedge, hgw, hconv⟩
  -- J̃-holomorphy of the limit
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨hwd z h1 h2, ?_⟩
  have hOo : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hJc : ContinuousAt (Jtilde H J) (w z) :=
    (hJa.2.1.continuousOn.continuousAt (hOo.mem_nhds (hw0 z h1.le h2.le)))
  have hA : Tendsto (fun j => Jtilde H J (v (φ j) z)) atTop (𝓝 (Jtilde H J (w z))) :=
    hJc.tendsto.comp (hval z ⟨h1.le, h2.le⟩)
  have happly : ∀ c : ℂ, Tendsto (fun j => fderiv ℝ (v (φ j)) z c) atTop (𝓝 (fderiv ℝ w z c)) :=
    fun c => ((ContinuousLinearMap.apply ℝ (V 1) c).continuous.tendsto _).comp (hder z h1 h2)
  have hlim : Tendsto (fun j => JHolomorphic.dbarJ (Jtilde H J) (v (φ j)) z) atTop
      (𝓝 (JHolomorphic.dbarJ (Jtilde H J) w z)) := by
    unfold JHolomorphic.dbarJ
    refine (happly 1).add ?_
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hA.prodMk_nhds (happly Complex.I))
  have hev0 : ∀ᶠ j in atTop, JHolomorphic.dbarJ (Jtilde H J) (v (φ j)) z = 0 := by
    filter_upwards [hRφ.eventually_gt_atTop z.re] with j hj
    exact (hhol (φ j) z ⟨h1, h2, hj⟩).2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun j hj => hj.symm))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π} ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w ∧
      (∀ x : ℝ, w x ∈ e '' K ∧ w (x + π * Complex.I) ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π})
        (iteratedFDerivWithin ℝ m w {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}) atTop Q :=
  bps_main H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb C hgrad

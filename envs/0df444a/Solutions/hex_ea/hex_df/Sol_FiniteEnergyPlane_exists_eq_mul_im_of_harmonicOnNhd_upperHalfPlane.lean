-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T17:58:37.345026+00:00
-- url     : https://prove2.me/submissions/9630015d-1a6c-451d-bfd2-0aad47f6ce48

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib
import Theorems.hex_9c.hex_46.Thm_FiniteEnergyPlane_eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero

open Set Metric Filter Topology

set_option linter.all false
set_option autoImplicit false


namespace BPHL

theorem harm_main (a : ℂ → ℝ) (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im}) (h0 : ∀ x : ℝ, a x = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ a z‖ ≤ C) :
    ∃ β : ℝ, ∀ z : ℂ, 0 ≤ z.im → a z = β * z.im := by
  set K := {z : ℂ | 0 ≤ z.im} with hK
  set U := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUK : U ⊆ K := fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im)
  have hconv : Convex ℝ K := convex_halfSpace_im_ge 0
  have hIU : Complex.I ∈ U := by simp [hU]
  have huniq : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hconv ⟨Complex.I, interior_maximal hUK hUo hIU⟩
  set D := fderivWithin ℝ a K with hD
  have hDc : ContinuousOn D K := ha.continuousOn_fderivWithin huniq le_rfl
  have hDU : ∀ z ∈ U, D z = fderiv ℝ a z := fun z hz =>
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hUo.mem_nhds hz) hUK)
  set G : ℂ → ℂ := fun z => (D z 1 : ℂ) - Complex.I * (D z Complex.I : ℂ) with hG
  have hGc : ContinuousOn G K := by
    have h1 : ContinuousOn (fun z => D z 1) K := hDc.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun z => D z Complex.I) K := hDc.clm_apply continuousOn_const
    exact (Complex.continuous_ofReal.comp_continuousOn h1).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2))
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    have hg := HarmonicAt.differentiableAt_complex_partial (hharm z hz)
    have heq : (fun z => (fderiv ℝ a z 1 : ℂ) - Complex.I * (fderiv ℝ a z Complex.I : ℂ)) =ᶠ[𝓝 z] G := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      simp only [hG, hDU w hw]
    exact (hg.congr_of_eventuallyEq heq.symm).differentiableWithinAt
  have hD1 : ∀ x : ℝ, D x 1 = 0 := by
    intro x
    have hxK : (x : ℂ) ∈ K := by simp [hK]
    have hA : HasFDerivWithinAt a (D x) K x :=
      ((ha.differentiableOn one_ne_zero) x hxK).hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun t : ℝ => a t) ((D x).comp Complex.ofRealCLM) Set.univ x :=
      hA.comp x Complex.ofRealCLM.hasFDerivWithinAt (fun t _ => by simp [hK])
    have hc' : HasFDerivAt (fun t : ℝ => a t) ((D x).comp Complex.ofRealCLM) x :=
      hasFDerivWithinAt_univ.1 hc
    have hz : HasFDerivAt (fun t : ℝ => a t) (0 : ℝ →L[ℝ] ℝ) x := by
      have : (fun t : ℝ => a t) = fun _ => (0:ℝ) := funext h0
      rw [this]; exact hasFDerivAt_const _ _
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hc'.unique hz)
    simpa using this
  have hGb : ∀ z : ℂ, 0 < z.im → ‖Complex.I * G z‖ ≤ 2 * C := by
    intro z hz
    rw [norm_mul, Complex.norm_I, one_mul]
    have hn := hC z hz
    rw [← hDU z hz] at hn
    have e1 : ‖((D z 1 : ℝ) : ℂ)‖ = ‖D z 1‖ := Complex.norm_real _
    have e2 : ‖Complex.I * ((D z Complex.I : ℝ) : ℂ)‖ = ‖D z Complex.I‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have b1 := (D z).le_opNorm 1
    have b2 := (D z).le_opNorm Complex.I
    rw [norm_one] at b1; rw [Complex.norm_I] at b2
    calc ‖G z‖ ≤ ‖((D z 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((D z Complex.I : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * C := by rw [e1, e2]; linarith
  have hreal : ∀ x : ℝ, (Complex.I * G x).im = 0 := by
    intro x; simp [hG, hD1 x]
  have hconst := FiniteEnergyPlane.eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero
    (fun z => Complex.I * G z) (hGd.const_mul Complex.I) (continuousOn_const.mul hGc) (2 * C)
    hGb hreal
  have hG0 : ∀ z ∈ K, G z = G 0 := by
    intro z hz
    have := hconst z 0 hz (by simp)
    exact mul_left_cancel₀ Complex.I_ne_zero this
  have hD01 : D 0 1 = 0 := by simpa using hD1 0
  set β : ℝ := D 0 Complex.I with hβ
  have hDz : ∀ z ∈ K, D z = β • Complex.imCLM := by
    intro z hz
    have e := hG0 z hz
    have r1 : D z 1 = D 0 1 := by simpa [hG] using congrArg Complex.re e
    have i1 : D z Complex.I = D 0 Complex.I := by simpa [hG] using congrArg Complex.im e
    ext v
    have hv : v = v.re • (1:ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp [r1, i1, hD01, hβ, mul_comm]
  have hgd : ∀ z, HasFDerivAt (fun z : ℂ => β * z.im) (β • Complex.imCLM) z := by
    intro z
    have := (Complex.imCLM.hasFDerivAt (x := z)).const_mul β
    simpa using this
  refine ⟨β, fun z hz => ?_⟩
  have := hconv.eqOn_of_fderivWithin_eq (f := a) (g := fun z : ℂ => β * z.im)
    (ha.differentiableOn one_ne_zero) (fun z _ => (hgd z).differentiableAt.differentiableWithinAt)
    huniq (fun z hz => by rw [((hgd z).hasFDerivWithinAt).fderivWithin (huniq z hz)]; exact hDz z hz)
    (x := 0) (by simp [hK]) (by simpa using h0 0)
  exact this hz

end BPHL

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im}) (h0 : ∀ x : ℝ, a x = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ a z‖ ≤ C) :
    ∃ β : ℝ, ∀ z : ℂ, 0 ≤ z.im → a z = β * z.im :=
  BPHL.harm_main a ha hharm h0 C hC

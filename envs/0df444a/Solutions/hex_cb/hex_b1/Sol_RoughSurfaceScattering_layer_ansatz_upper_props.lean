-- Prove2me | solution 1 for RoughSurfaceScattering.layer_ansatz_upper_props
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:35:49.457765+00:00
-- url     : https://prove2.me/submissions/6af1475a-bf7e-4773-89e0-44e57d638f7e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_a0.hex_01.Thm_RoughSurfaceScattering_upper_lp_helmholtz_above
import Theorems.hex_1b.hex_98.Thm_RoughSurfaceScattering_upper_lp_bounded_above
import Theorems.hex_a3.hex_d8.Thm_RoughSurfaceScattering_upper_lp_uprc_rep
import Theorems.hex_cb.hex_05.Thm_RoughSurfaceScattering_upper_ansatz_strip_bc1

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, fsup f < h ∧ ∃ Dup : R2 → (R2 →L[ℝ] ℂ),
      ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) (Dplus f) ∧
      IsBC1On (stripPlus f h) (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) Dup ∧
      IsHelmholtzOn (Dplus f) kp (fun x => doubleLayer f kp hm 1 φ x +
        singleLayer f kp hm 1 ψ x + (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) ∧
      (∃ C : ℝ, ∀ x ∈ Dplus f, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)‖ ≤ C) ∧
      IsUPRC (Dplus f) kp (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) := by
  set u : R2 → ℂ := fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x with hu
  set w : R2 → ℂ := fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
    (if f (x 0) < x 1 then 0 else φ (x 0) / 2) with hw
  have heq : ∀ x ∈ Dplus f, w x = u x := by
    intro x hx
    have : f (x 0) < x 1 := hx
    simp [hw, hu, this]
  have hopen : IsOpen (Dplus f) := by
    have hfc : Continuous f := hf.1.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨hC2, hH⟩ := upper_lp_helmholtz_above f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨C, hCb⟩ := upper_lp_bounded_above f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨h0, χ, hχ, hsub, hrep⟩ := upper_lp_uprc_rep f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨h, hh, Dup, hbc⟩ := upper_ansatz_strip_bc1 f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
  have hHw : IsHelmholtzOn (Dplus f) kp w := by
    intro x hx
    have hev : w =ᶠ[nhds x] u :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) heq
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, heq x hx]
    exact hH x hx
  refine ⟨h, hh, Dup, ?_, hbc, hHw, ⟨C, fun x hx => ?_⟩, hHw, h0, χ, hχ, hsub, fun x hx => ?_⟩
  · exact hC2.congr heq
  · show ‖w x‖ ≤ C
    rw [heq x hx]; exact hCb x hx
  · show w x = _
    rw [heq x (hsub hx)]; exact hrep x hx

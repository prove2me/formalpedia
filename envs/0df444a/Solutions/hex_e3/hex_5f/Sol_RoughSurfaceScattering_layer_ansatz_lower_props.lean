-- Prove2me | solution 1 for RoughSurfaceScattering.layer_ansatz_lower_props
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:43:02.626166+00:00
-- url     : https://prove2.me/submissions/5e0aefb8-010b-4c5b-a8b6-4fe5d4fdfa7f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_22.hex_ff.Thm_RoughSurfaceScattering_lower_lp_helmholtz_below
import Theorems.hex_1a.hex_35.Thm_RoughSurfaceScattering_lower_lp_bounded_below
import Theorems.hex_11.hex_da.Thm_RoughSurfaceScattering_lower_lp_dprc_rep
import Theorems.hex_2d.hex_53.Thm_RoughSurfaceScattering_lower_ansatz_strip_bc1

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, h < finf f ∧ ∃ Dum : R2 → (R2 →L[ℝ] ℂ),
      ContDiffOn ℝ 2 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) (Dminus f) ∧
      IsBC1On (stripMinus f h) (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) Dum ∧
      IsHelmholtzOn (Dminus f) km (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) ∧
      (∃ C : ℝ, ∀ x ∈ Dminus f, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))‖ ≤ C) ∧
      IsDPRC (Dminus f) km (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) := by
  set v : R2 → ℂ := fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
    singleLayer f km hp (-1) ψ x) with hv
  set w : R2 → ℂ := fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
    singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2))) with hw
  have heq : ∀ x ∈ Dminus f, w x = v x := by
    intro x hx
    have : x 1 < f (x 0) := hx
    simp [hw, hv, this]
  have hopen : IsOpen (Dminus f) := by
    have hfc : Continuous f := hf.1.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨hC2, hH⟩ := lower_lp_helmholtz_below f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
  obtain ⟨C, hCb⟩ := lower_lp_bounded_below f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
  obtain ⟨h0, χ, hχ, hsub, hrep⟩ := lower_lp_dprc_rep f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
  obtain ⟨h, hh, Dum, hbc⟩ := lower_ansatz_strip_bc1 f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
  have hHw : IsHelmholtzOn (Dminus f) km w := by
    intro x hx
    have hev : w =ᶠ[nhds x] v :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) heq
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, heq x hx]
    exact hH x hx
  refine ⟨h, hh, Dum, ?_, hbc, hHw, ⟨C, fun x hx => ?_⟩, hHw, h0, χ, hχ, hsub, fun x hx => ?_⟩
  · exact hC2.congr heq
  · show ‖w x‖ ≤ C
    rw [heq x hx]; exact hCb x hx
  · show w x = _
    rw [heq x (hsub hx)]; exact hrep x hx

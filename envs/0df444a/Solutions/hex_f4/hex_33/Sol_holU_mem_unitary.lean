-- Prove2me | solution 1 for holU_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:55.777114+00:00
-- url     : https://prove2.me/submissions/f1f197a6-f968-41b8-b627-3dc07baf5ca7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_b7.hex_68.Thm_holR_mem_unitary

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hcirc : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) :
    holV F k r ∈ unitary (L2N →L[ℂ] L2N) ∧ holH F k r ∈ unitary (L2N →L[ℂ] L2N) ∧
      holU F k r ∈ unitary (L2N →L[ℂ] L2N) := by
  have hV : holV F k r ∈ unitary (L2N →L[ℂ] L2N) :=
    holW_mem_unitary k hU hF hcirc ⟨by positivity, le_rfl⟩
  have hR := holR_mem_unitary k hU hF hseg hr
  have hH : holH F k r ∈ unitary (L2N →L[ℂ] L2N) :=
    mul_mem (mul_mem (Unitary.star_mem hR) hV) hR
  exact ⟨hV, hH, Unitary.star_mem hH⟩

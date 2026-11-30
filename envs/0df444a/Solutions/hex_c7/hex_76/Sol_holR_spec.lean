-- Prove2me | solution 1 for holR_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:35.142974+00:00
-- url     : https://prove2.me/submissions/9cd02d30-a603-47ed-9781-134b044903ba

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d9.hex_20.Thm_exists_linear_ode_Ico
public import Theorems.hex_ab.hex_ea.Thm_opODESol_spec
public import Theorems.hex_6b.hex_c7.Thm_continuousOn_coefRad

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) :
    holR F k 0 = 1 ∧ ∀ r ∈ Ico 0 1,
      HasDerivWithinAt (holR F k) (coefRad F k r * holR F k r) (Ico 0 1) r := by
  obtain ⟨W, hW0, hW⟩ := exists_linear_ode_Ico (continuousOn_coefRad k hU hF hseg)
  exact opODESol_spec ⟨W, hW0, hW⟩

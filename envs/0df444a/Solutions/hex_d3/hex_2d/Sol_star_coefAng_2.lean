-- Prove2me | solution 2 for star_coefAng
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:13.768704+00:00
-- url     : https://prove2.me/submissions/2afb203a-9343-4fda-8f0a-b7b8d75ca492

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_7f.hex_50.Thm_star_real_smul_opX_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution (r θ : ℝ) : star (coefAng F k r θ) = -coefAng F k r θ :=
  star_real_smul_opX_add k _ _

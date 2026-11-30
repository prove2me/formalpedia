-- Prove2me | solution 2 for star_coefRad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:15.608347+00:00
-- url     : https://prove2.me/submissions/34c4240e-8b04-4eea-bd5e-27c91fc2bc3b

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
theorem _root_.solution (r : ℝ) : star (coefRad F k r) = -coefRad F k r :=
  star_real_smul_opX_add k _ _

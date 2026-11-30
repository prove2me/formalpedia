-- Prove2me | solution 1 for LiCriterion.unit_circle_polar_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:17.851406+00:00
-- url     : https://prove2.me/submissions/d82b39ea-5471-4fcf-bfdc-9247074b6bd8

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ θ : ℝ, w = Complex.exp (θ * Complex.I) := by
  -- Use Complex.arg to get the angle
  use Complex.arg w
  -- On the unit circle, w = e^(i·arg(w))
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw] at h
  simpa using h.symm
end LiCriterion

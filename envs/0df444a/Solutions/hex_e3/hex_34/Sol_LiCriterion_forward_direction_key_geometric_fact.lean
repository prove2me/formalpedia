-- Prove2me | solution 1 for LiCriterion.forward_direction_key_geometric_fact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:45.744456+00:00
-- url     : https://prove2.me/submissions/8a577261-6d2c-427f-9bf1-8a4dce1e3aff

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_a8.hex_da.Thm_LiCriterion_modulus_one_minus_one_div_on_critical_line
import Theorems.hex_e5.hex_2d.Thm_LiCriterion_unit_circle_polar_form
import Theorems.hex_3d.hex_6f.Thm_LiCriterion_real_part_of_unit_circle_power
import Theorems.hex_15.hex_06.Thm_LiCriterion_one_minus_cos_nonneg

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution :
    ∀ (ρ : ℂ), ρ ≠ 0 → ρ.re = 1/2 →
      ∀ n : ℕ, ∃ θ : ℝ, (1 - 1/ρ)^n = Complex.exp (n * θ * Complex.I) ∧
                         0 ≤ 1 - ((1 - 1/ρ)^n).re := by
  intro ρ hρ_ne h_half n
  -- Step 1: |1 - 1/ρ| = 1
  have h_mod := modulus_one_minus_one_div_on_critical_line ρ hρ_ne h_half
  -- Step 2: Parametrize 1 - 1/ρ = e^(iθ)
  obtain ⟨θ, h_polar⟩ := unit_circle_polar_form (1 - 1/ρ) h_mod
  use θ
  constructor
  · -- Show (1 - 1/ρ)^n = e^(inθ)
    rw [h_polar, ← Complex.exp_nat_mul]
    congr 1
    ring
  · -- Show 0 ≤ 1 - Re((1 - 1/ρ)^n)
    rw [h_polar, real_part_of_unit_circle_power]
    exact one_minus_cos_nonneg (n * θ)
end LiCriterion

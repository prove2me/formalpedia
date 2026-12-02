-- Prove2me | solution 1 for UnitaryProducts.Paper.entry_rounding_obstruction_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:28.091239+00:00
-- url     : https://prove2.me/submissions/782d80ac-4eb4-4386-ba38-9a1e793fc25a

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Theorems.hex_6f.hex_24.Thm_UnitaryProducts_Paper_entry_rounding_obstruction

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {a b : ℝ} (hab : a ≠ b) :
    0 < Real.pi / |a - b| ∧
      ‖UnitaryProducts.evol (Matrix.diagonal ![(a : ℂ), -(a : ℂ)]) (Real.pi / |a - b|) -
          UnitaryProducts.evol (Matrix.diagonal ![(b : ℂ), -(b : ℂ)]) (Real.pi / |a - b|)‖ = 2 := by
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨div_pos Real.pi_pos (abs_pos.2 hne), ?_⟩
  rw [entry_rounding_obstruction]
  rcases hne.lt_or_gt with h | h
  · rw [abs_of_neg h, div_neg, neg_mul, div_mul_cancel₀ _ hne, neg_div, Real.sin_neg, abs_neg,
      Real.sin_pi_div_two, abs_one, mul_one]
  · rw [abs_of_pos h, div_mul_cancel₀ _ hne, Real.sin_pi_div_two, abs_one, mul_one]
end UnitaryProducts.Paper

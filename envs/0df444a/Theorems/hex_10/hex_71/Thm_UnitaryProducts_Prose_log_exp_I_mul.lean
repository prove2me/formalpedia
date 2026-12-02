-- Prove2me | Theorems.hex_10.hex_71.Thm_UnitaryProducts_Prose_log_exp_I_mul
-- name    : UnitaryProducts.Prose.log_exp_I_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:15.413623+00:00
-- url     : https://prove2.me/theorems/1071a0b5-c2da-5bb0-964f-69d67eb52285
-- title:
--   Prose: log exp I mul
-- statement:
--   Section 4, proof of the logarithm lemma: the principal scalar logarithm on the open turn.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L73-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L73-L77

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.log_exp_I_mul {θ : ℝ} (hθ : |θ| < π) :
    Complex.log (Complex.exp (I * (θ : ℂ))) = I * (θ : ℂ) := by sorry

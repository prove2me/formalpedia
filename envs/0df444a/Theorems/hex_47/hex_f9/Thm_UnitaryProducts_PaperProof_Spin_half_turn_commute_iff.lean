-- Prove2me | Theorems.hex_47.hex_f9.Thm_UnitaryProducts_PaperProof_Spin_half_turn_commute_iff
-- name    : UnitaryProducts.PaperProof.Spin.half_turn_commute_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:32.525794+00:00
-- url     : https://prove2.me/theorems/47f93c2b-1618-5693-b9c6-0e37e6243eee
-- title:
--   Spin: half turn commute iff
-- statement:
--   Two sampled half-turns commute exactly when the sine of their axis
--   separation vanishes. Multiplying both axes by `-i` does not change this condition.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L31-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L31-L46

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.half_turn_commute_iff (a b : ℝ) :
    Commute ((-I) • axis a) ((-I) • axis b) ↔ Real.sin (b - a) = 0 := by sorry

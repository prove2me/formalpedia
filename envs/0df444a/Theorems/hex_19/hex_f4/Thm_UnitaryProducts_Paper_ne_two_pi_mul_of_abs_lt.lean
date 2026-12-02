-- Prove2me | Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
-- name    : UnitaryProducts.Paper.ne_two_pi_mul_of_abs_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:44.155462+00:00
-- url     : https://prove2.me/theorems/19f427da-2f16-5ded-b8e2-8c4e3bb04b1f
-- title:
--   Paper: ne two pi mul of abs lt
-- statement:
--   Width below $2\pi$ excludes resonance: if $|x|<2\pi$, then
--   $x\notin2\pi\mathbb Z\setminus\{0\}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L85-L90
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L85-L90

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.ne_two_pi_mul_of_abs_lt {x : ℝ} (hx : |x| < 2 * π) (n : ℤ) (hn : n ≠ 0) :
    x ≠ 2 * π*n := by sorry

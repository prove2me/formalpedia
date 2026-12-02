-- Prove2me | Theorems.hex_2d.hex_74.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_inner
-- name    : UnitaryProducts.PaperProof.cubicPowDerivative_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:55.945244+00:00
-- url     : https://prove2.me/theorems/2d74aaec-43cb-5110-9dcf-4150ccb1e21e
-- title:
--   Paper Proof: cubic Pow Derivative inner
-- statement:
--   The noncommutative power derivative on an inner derivation telescopes.
--   Each summand is the difference of two adjacent terms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L26-L38
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L26-L38

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.cubicPowDerivative_inner {A : Type*} [NormedRing A] (a b : A) (n : ℕ) :
    cubicPowDerivative a (a * b - b * a) n = a ^ n * b - b * a ^ n := by sorry

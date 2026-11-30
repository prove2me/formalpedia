-- Prove2me | Theorems.hex_24.hex_ac.Thm_FourierJacobi_Valuations_nonzero_of_integer_valuation
-- name    : FourierJacobi.Valuations.nonzero_of_integer_valuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:27:59.456792+00:00
-- url     : https://prove2.me/theorems/24acf511-b857-4ef1-9e67-a317be138530
-- title:
--   Valuations: nonzero of integer valuation
-- statement:
--   The Valuations construction uses the nonzero of integer valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L158-L161
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L158-L161

import Definitions.hex_79.hex_49.Def_FourierJacobi_Algebra_Matrices
import Definitions.hex_02.hex_be.Def_FourierJacobi_Valuations_Cartan
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.LinearCombination
import Definitions.hex_db.hex_ff.Def_FourierJacobi_Valuations_MatrixBridge
set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Valuations
open LocalMatrix
variable {K : Type*} [Field K]

theorem FourierJacobi.Valuations.nonzero_of_integer_valuation (v : AddValuation K (WithTop ℤ))
    (x : K) (k : ℤ) (hk : v x = k) : x ≠ 0 := by sorry

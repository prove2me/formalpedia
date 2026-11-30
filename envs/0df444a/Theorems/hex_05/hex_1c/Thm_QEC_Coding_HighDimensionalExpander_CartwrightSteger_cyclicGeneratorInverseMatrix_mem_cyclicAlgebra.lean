-- Prove2me | Theorems.hex_05.hex_1c.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_cyclicGeneratorInverseMatrix_mem_cyclicAlgebra
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicGeneratorInverseMatrix_mem_cyclicAlgebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:52:16.198269+00:00
-- url     : https://prove2.me/theorems/051c41bd-6094-4597-a484-f76018422cd0
-- title:
--   Cartwright Steger: cyclic Generator Inverse Matrix mem cyclic Algebra
-- statement:
--   The Cartwright Steger construction uses the cyclic Generator Inverse Matrix mem cyclic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/CyclicAlgebra/CyclicAlgebra.lean#L387-L391
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/CyclicAlgebra/CyclicAlgebra.lean#L387-L391

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicGeneratorInverseMatrix_mem_cyclicAlgebra
    (P : BasePrime) (r : Rank) :
    cyclicGeneratorInverseMatrix P r ∈ CyclicAlgebra P r := by sorry

-- Prove2me | Theorems.hex_06.hex_d6.Thm_BN_Spectral_Variational_inner_vecMulVec_vecMulVec
-- name    : BN.Spectral.Variational.inner_vecMulVec_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:21.023728+00:00
-- url     : https://prove2.me/theorems/06d6da18-33d2-498c-98de-aa2c932c9917
-- title:
--   Variational: inner vec Mul Vec vec Mul Vec
-- statement:
--   The Variational construction uses the inner vec Mul Vec vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L352-L355
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L352-L355

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.Spectral.Variational.inner_vecMulVec_vecMulVec (u v : n → ℝ) :
    inner (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by sorry

alias «BN».«inner_vecMulVec_vecMulVec» := BN.Spectral.Variational.inner_vecMulVec_vecMulVec

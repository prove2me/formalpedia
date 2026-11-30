-- Prove2me | Theorems.hex_3c.hex_89.Thm_P2M_BN_GramAux_inner_vecMulVec__434eb6c13f30
-- name    : P2M_BN_GramAux_inner_vecMulVec__434eb6c13f30
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:37:14.255031+00:00
-- url     : https://prove2.me/theorems/3c894ed4-6737-4999-ba81-780ade094cae
-- title:
--   P2 M BN Gram Aux inner vec Mul Vec  434eb6c13f30: P2 M BN Gram Aux inner vec Mul Vec  434eb6c13f30
-- statement:
--   The P2 M BN Gram Aux inner vec Mul Vec  434eb6c13f30 construction uses the P2 M BN Gram Aux inner vec Mul Vec  434eb6c13f30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L349-L361
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L349-L361

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_GramAux_inner_vecMulVec__434eb6c13f30 (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (vecMulVec u u) = u ⬝ᵥ C *ᵥ u := by sorry

alias «BN».«GramAux».«inner_vecMulVec'» := P2M_BN_GramAux_inner_vecMulVec__434eb6c13f30

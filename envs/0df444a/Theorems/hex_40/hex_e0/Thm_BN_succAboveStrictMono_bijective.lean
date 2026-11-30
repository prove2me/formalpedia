-- Prove2me | Theorems.hex_40.hex_e0.Thm_BN_succAboveStrictMono_bijective
-- name    : BN.succAboveStrictMono_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:00:57.175384+00:00
-- url     : https://prove2.me/theorems/40e09ecd-6480-509f-85df-9ff455dfe62c
-- title:
--   BN: succ Above Strict Mono bijective
-- statement:
--   The BN construction uses the succ Above Strict Mono bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L154-L158
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L154-L158

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]

theorem BN.succAboveStrictMono_bijective : Bijective succAboveStrictMono := by sorry

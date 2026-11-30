-- Prove2me | Theorems.hex_19.hex_60.Thm_BN_isCompletelyPositive_M_Xconfig_of_p_eq_zero
-- name    : BN.isCompletelyPositive_M_Xconfig_of_p_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:56:46.542974+00:00
-- url     : https://prove2.me/theorems/1960a454-fc22-5b78-b09a-db05fa25c498
-- title:
--   BN: is Completely Positive M Xconfig of p eq zero
-- statement:
--   The case `p = 0` has `H i = 0` for every `i`, hence `γ = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L485-L491
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L485-L491

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.isCompletelyPositive_M_Xconfig_of_p_eq_zero [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin 0 → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by sorry

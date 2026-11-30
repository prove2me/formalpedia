-- Prove2me | Theorems.hex_2b.hex_5b.Thm_P2M_BN_config__eq_zero_of_p_eq_zero_bfaf21135daf
-- name    : P2M_BN_config__eq_zero_of_p_eq_zero_bfaf21135daf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:53:27.7754+00:00
-- url     : https://prove2.me/theorems/2b5b9daf-8c17-5416-bcd2-b132dc740dd5
-- title:
--   P2 M BN config  eq zero of p eq zero bfaf21135daf: P2 M BN config  eq zero of p eq zero bfaf21135daf
-- statement:
--   The P2 M BN config  eq zero of p eq zero bfaf21135daf construction uses the P2 M BN config  eq zero of p eq zero bfaf21135daf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L479-L482
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L479-L482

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

theorem P2M_BN_config__eq_zero_of_p_eq_zero_bfaf21135daf (s t : Fin k → ℝ) (ρ x : Fin 0 → ℝ) :
    configγ s t ρ x = 0 := by sorry

alias «BN».«configγ_eq_zero_of_p_eq_zero» := P2M_BN_config__eq_zero_of_p_eq_zero_bfaf21135daf

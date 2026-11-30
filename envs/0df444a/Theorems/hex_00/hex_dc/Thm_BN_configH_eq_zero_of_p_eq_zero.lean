-- Prove2me | Theorems.hex_00.hex_dc.Thm_BN_configH_eq_zero_of_p_eq_zero
-- name    : BN.configH_eq_zero_of_p_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:28.369132+00:00
-- url     : https://prove2.me/theorems/00dcf9cf-e81d-577e-9fdb-7fe116a12841
-- title:
--   BN: config H eq zero of p eq zero
-- statement:
--   The BN construction uses the config H eq zero of p eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L475-L477
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L475-L477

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

theorem BN.configH_eq_zero_of_p_eq_zero (t : Fin k → ℝ) (ρ x : Fin 0 → ℝ)
    (i : Fin k) : configH t ρ x i = 0 := by sorry

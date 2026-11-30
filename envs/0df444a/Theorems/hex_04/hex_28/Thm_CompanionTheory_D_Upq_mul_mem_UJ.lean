-- Prove2me | Theorems.hex_04.hex_28.Thm_CompanionTheory_D_Upq_mul_mem_UJ
-- name    : CompanionTheory.D.Upq.mul_mem_UJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T02:45:11.626331+00:00
-- url     : https://prove2.me/theorems/0428ee2f-42cf-4e5c-a1bd-03222fe39811
-- title:
--   Upq: mul mem UJ
-- statement:
--   The Upq construction uses the mul mem UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/PolarUH.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/PolarUH.lean#L54-L58

import Mathlib
import Definitions.hex_5f.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_CoePolarExpHomeomorphComplexApply
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_e5.hex_da.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_PolarUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option linter.unusedSectionVars false
variable {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m ℂ}

theorem CompanionTheory.D.Upq.mul_mem_UJ {a b : Matrix m m ℂ} (ha : aᴴ * J * a = J) (hb : bᴴ * J * b = J) :
    (a * b)ᴴ * J * (a * b) = J := by sorry

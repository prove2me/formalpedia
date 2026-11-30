-- Prove2me | Theorems.hex_27.hex_cc.Thm_PIW_AdelClassFin_stKFin_of
-- name    : PIW.AdelClassFin.stKFin_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T13:29:13.165061+00:00
-- url     : https://prove2.me/theorems/27cc3e52-85e4-42d9-aebf-b988089575d4
-- title:
--   Adel Class Fin: st KFin of
-- statement:
--   The Adel Class Fin construction uses the st KFin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/KsetMulVecMem.lean#L29-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/KsetMulVecMem.lean#L29-L81

import Mathlib
import Definitions.hex_c0.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StGenusOf
import Definitions.hex_34.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictPlan
import Definitions.hex_ea.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_KsetMulVecMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix

theorem PIW.AdelClassFin.stKFin_of (hL : StLatFin) : StKFin := by sorry

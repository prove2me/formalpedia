-- Prove2me | Theorems.hex_0d.hex_9d.Thm_PIW_AdelClassFin_stKFin
-- name    : PIW.AdelClassFin.stKFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:56:44.751866+00:00
-- url     : https://prove2.me/theorems/0d9d8230-6e90-4c44-8b27-f537935f9c8b
-- title:
--   Adel Class Fin: st KFin
-- statement:
--   The Adel Class Fin construction uses the st KFin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/Partial.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/Partial.lean#L11-L11

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_IsImgTrans
import Definitions.hex_ea.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_KsetMulVecMem
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_dd.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StHOfOpen
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_Partial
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

theorem PIW.AdelClassFin.stKFin : StKFin := by sorry

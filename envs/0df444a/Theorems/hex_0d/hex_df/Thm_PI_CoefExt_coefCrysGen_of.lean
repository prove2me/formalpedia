-- Prove2me | Theorems.hex_0d.hex_df.Thm_PI_CoefExt_coefCrysGen_of
-- name    : PI.CoefExt.coefCrysGen_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:31:43.049091+00:00
-- url     : https://prove2.me/theorems/0ddf8677-d770-4fe3-8b37-9898ba43676e
-- title:
--   Coef Ext: coef Crys Gen of
-- statement:
--   The Coef Ext construction uses the coef Crys Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L88-L97

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt

theorem PI.CoefExt.coefCrysGen_of (hI : InvBaseChange) : Formalism.MainNotions.N.GlobalTheory.CoefCrysGen := by sorry

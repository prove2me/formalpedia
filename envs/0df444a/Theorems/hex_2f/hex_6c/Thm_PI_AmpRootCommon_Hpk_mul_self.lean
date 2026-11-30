-- Prove2me | Theorems.hex_2f.hex_6c.Thm_PI_AmpRootCommon_Hpk_mul_self
-- name    : PI.AmpRootCommon.Hpk_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:37:08.9991+00:00
-- url     : https://prove2.me/theorems/2f6cee76-7ca6-42f6-b778-fecb1b5286b4
-- title:
--   Amp Root Common: Hpk mul self
-- statement:
--   The Amp Root Common construction uses the Hpk mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L40-L54

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem PI.AmpRootCommon.Hpk_mul_self : Hpk k r * Hpk k r = 1 := by sorry

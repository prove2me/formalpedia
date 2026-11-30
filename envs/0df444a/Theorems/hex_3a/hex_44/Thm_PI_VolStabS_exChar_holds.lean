-- Prove2me | Theorems.hex_3a.hex_44.Thm_PI_VolStabS_exChar_holds
-- name    : PI.VolStabS.exChar_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:03:10.798607+00:00
-- url     : https://prove2.me/theorems/3a443010-c155-59bd-840f-81d292796347
-- title:
--   Vol Stab S: ex Char holds
-- statement:
--   The Vol Stab S construction uses the ex Char holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExChar.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExChar.lean#L11-L30

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1c.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct

theorem PI.VolStabS.exChar_holds : ExChar := by sorry

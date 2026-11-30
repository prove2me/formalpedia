-- Prove2me | Theorems.hex_1c.hex_e7.Thm_PI_VolStabS_isReduced_tens_field
-- name    : PI.VolStabS.isReduced_tens_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:01:43.602219+00:00
-- url     : https://prove2.me/theorems/1ce7745d-4ea7-4ad6-88f9-4672c81ca2e3
-- title:
--   Vol Stab S: is Reduced tens field
-- statement:
--   The Vol Stab S construction uses the is Reduced tens field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfSS.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfSS.lean#L11-L15

import Mathlib
import Definitions.hex_50.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfFS
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct

theorem PI.VolStabS.isReduced_tens_field (F E C : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Field C] [Algebra F C] : IsReduced (C ⊗[F] E) := by sorry

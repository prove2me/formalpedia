-- Prove2me | Theorems.hex_08.hex_df.Thm_PI_Final_FglPhSplit_norm_units_of_calculation
-- name    : PI.Final.FglPhSplit.norm_units_of_calculation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:31:32.92704+00:00
-- url     : https://prove2.me/theorems/08dfed9e-c74c-4532-91f3-2b1e2ca2f611
-- title:
--   Fgl Ph Split: norm units of calculation
-- statement:
--   The Fgl Ph Split construction uses the norm units of calculation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FglPhSplit.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FglPhSplit.lean#L10-L12

import Mathlib
import Definitions.hex_5d.hex_6b.Def_Formalism_PeriodIntegrals_FglPhSplit
import Definitions.hex_47.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_Development
import Definitions.hex_48.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_AddPreservesExpCongruence
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_d3.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_ExpCongruenceExtendsToSum
import Definitions.hex_1b.hex_4e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPhSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.Final PI.Final.FglPhSplit

theorem PI.Final.FglPhSplit.norm_units_of_calculation : PI.FglPhSplit.Target := by sorry

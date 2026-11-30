-- Prove2me | Theorems.hex_14.hex_f4.Thm_split_pair_generation
-- name    : split_pair_generation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:36:15.668199+00:00
-- url     : https://prove2.me/theorems/14f4a890-3abe-4279-a130-1395ab0893fa
-- title:
--   split pair generation: split pair generation
-- statement:
--   The split pair generation construction uses the split pair generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SplitPairGen.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SplitPairGen.lean#L5-L5

import Mathlib
import Definitions.hex_df.hex_cf.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairGlue
import Definitions.hex_2f.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairLocal
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem split_pair_generation : Formalism.L2.PairingIndexBounds.Eq.SqG.SplitPairGen := by sorry

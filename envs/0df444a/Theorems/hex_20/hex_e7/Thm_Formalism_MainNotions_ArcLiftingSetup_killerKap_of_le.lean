-- Prove2me | Theorems.hex_20.hex_e7.Thm_Formalism_MainNotions_ArcLiftingSetup_killerKap_of_le
-- name    : Formalism.MainNotions.ArcLiftingSetup.killerKap_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:54:41.069981+00:00
-- url     : https://prove2.me/theorems/20e7921c-e99a-5854-b3a5-cbea79f8c5ac
-- title:
--   Arc Lifting Setup: killer Kap of le
-- statement:
--   The Arc Lifting Setup construction uses the killer Kap of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L253-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L253-L261

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.ArcLiftingSetup.killerKap_of_le {C : ℝ} (hC : 8 ≤ C) : KillerKap C := by sorry

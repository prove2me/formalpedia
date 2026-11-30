-- Prove2me | Theorems.hex_1f.hex_01.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_two_to_six
-- name    : Formalism.MainNotions.UnusedSlot33.field_lemmas_two_to_six
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:04:06.912233+00:00
-- url     : https://prove2.me/theorems/1f0125a4-47b2-5b63-bd14-edf3b94796ef
-- title:
--   Unused Slot33: field lemmas two to six
-- statement:
--   The Unused Slot33 construction uses the field lemmas two to six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CMFieldLemmas.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CMFieldLemmas.lean#L17-L19

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_2e.hex_4e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_DroppingPropositionHolds
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
import Definitions.hex_a9.hex_70.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightHolds
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions

theorem Formalism.MainNotions.UnusedSlot33.field_lemmas_two_to_six (D : D7) (sc : Scale) :
    Conclusion2 D ∧ PointsLemma D ∧ Conclusion4 D 100 ∧ TorusPairsWithVariant D ∧ Conclusion6 D sc := by sorry

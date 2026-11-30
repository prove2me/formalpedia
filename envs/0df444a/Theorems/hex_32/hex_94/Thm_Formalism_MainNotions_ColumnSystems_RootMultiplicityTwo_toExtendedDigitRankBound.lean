-- Prove2me | Theorems.hex_32.hex_94.Thm_Formalism_MainNotions_ColumnSystems_RootMultiplicityTwo_toExtendedDigitRankBound
-- name    : Formalism.MainNotions.ColumnSystems.RootMultiplicityTwo.toExtendedDigitRankBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:41.002194+00:00
-- url     : https://prove2.me/theorems/329413a5-271b-55f9-9768-989918256598
-- title:
--   Root Multiplicity Two: to Extended Digit Rank Bound
-- statement:
--   The Root Multiplicity Two construction uses the to Extended Digit Rank Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L442-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L442-L451

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.RootMultiplicityTwo.toExtendedDigitRankBound {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (h : RootMultiplicityTwo D C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : ExtendedDigitRankBound D C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry

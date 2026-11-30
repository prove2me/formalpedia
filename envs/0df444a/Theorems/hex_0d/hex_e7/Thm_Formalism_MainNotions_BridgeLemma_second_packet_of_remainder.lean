-- Prove2me | Theorems.hex_0d.hex_e7.Thm_Formalism_MainNotions_BridgeLemma_second_packet_of_remainder
-- name    : Formalism.MainNotions.BridgeLemma.second_packet_of_remainder
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:57.743482+00:00
-- url     : https://prove2.me/theorems/0de7eedb-5545-5851-9fbd-b1713db508d7
-- title:
--   Bridge Lemma: second packet of remainder
-- statement:
--   The Bridge Lemma construction uses the second packet of remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L662-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L662-L663

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps) (g : UniformConstantsAndStatements.Given)

theorem Formalism.MainNotions.BridgeLemma.second_packet_of_remainder (a : UniformConstantsAndStatements.AdmC) {C : ℝ} (hP : PX.PairAbsF Fm) (hR : SecondPacketRemainder Fm g a C) :
    UniformConstantsAndStatements.DeterminantValueFamily Fm g a C := by sorry

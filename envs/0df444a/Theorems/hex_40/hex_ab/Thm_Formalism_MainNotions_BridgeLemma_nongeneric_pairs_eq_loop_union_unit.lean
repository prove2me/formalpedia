-- Prove2me | Theorems.hex_40.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_pairs_eq_loop_union_unit
-- name    : Formalism.MainNotions.BridgeLemma.nongeneric_pairs_eq_loop_union_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:58:22.781957+00:00
-- url     : https://prove2.me/theorems/40ab65b4-bccc-5c71-88dd-3eb5b0840dfd
-- title:
--   Bridge Lemma: nongeneric pairs eq loop union unit
-- statement:
--   The Bridge Lemma construction uses the nongeneric pairs eq loop union unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L23-L32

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
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.nongeneric_pairs_eq_loop_union_unit (u u' : D.what₂.Word) :
    (pairsIn D.s (famNG D.s) : Set (D.s.Pair u u')) = ngLoop D u u' ∪ ngOne D u u' := by sorry

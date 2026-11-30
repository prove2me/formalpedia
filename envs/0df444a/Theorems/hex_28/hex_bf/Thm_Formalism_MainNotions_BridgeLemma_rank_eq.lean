-- Prove2me | Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_rank_eq
-- name    : Formalism.MainNotions.BridgeLemma.rank_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:55.994593+00:00
-- url     : https://prove2.me/theorems/28bf4958-42af-581a-a925-4f793f7d381f
-- title:
--   Bridge Lemma: rank eq
-- statement:
--   The Bridge Lemma construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplitsCompletelyIff.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplitsCompletelyIff.lean#L12-L14

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_b0.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplitsCompletelyIff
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain

theorem Formalism.MainNotions.BridgeLemma.rank_eq (D : D7) : D.R.r = D.R.k + 2 * D.R.rS + 1 := by sorry

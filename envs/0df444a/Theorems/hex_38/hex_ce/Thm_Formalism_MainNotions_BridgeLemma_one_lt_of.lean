-- Prove2me | Theorems.hex_38.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_lt_of
-- name    : Formalism.MainNotions.BridgeLemma.one_lt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:56:04.29065+00:00
-- url     : https://prove2.me/theorems/38cec19f-b51d-423f-9d72-bed298cdc3c0
-- title:
--   Bridge Lemma: one lt of
-- statement:
--   The Bridge Lemma construction uses the one lt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/OwnEvIntro.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/OwnEvIntro.lean#L25-L26

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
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
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.BridgeLemma.one_lt_of {x : ℝ} (hx : Fm.x1 < x) : 1 < x := by sorry

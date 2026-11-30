-- Prove2me | Theorems.hex_0b.hex_db.Thm_Formalism_MainNotions_Pf14_fr_lex
-- name    : Formalism.MainNotions.Pf14.fr_lex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:04.548464+00:00
-- url     : https://prove2.me/theorems/0bdbabfc-2315-543a-bf92-63397ec7042c
-- title:
--   Pf14: fr lex
-- statement:
--   The Pf14 construction uses the fr lex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L93-L99

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Pf14.fr_lex (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) {j j' : ℤ} (hjj : j < j') {l l' : ℕ} (hl : l < r) (hl' : l' < r) :
    F.fr j l < F.fr j' l' := by sorry

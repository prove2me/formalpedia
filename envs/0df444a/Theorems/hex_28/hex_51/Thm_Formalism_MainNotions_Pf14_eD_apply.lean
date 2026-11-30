-- Prove2me | Theorems.hex_28.hex_51.Thm_Formalism_MainNotions_Pf14_eD_apply
-- name    : Formalism.MainNotions.Pf14.eD_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:08.872767+00:00
-- url     : https://prove2.me/theorems/28510875-7c9f-5f98-8dc5-3e2f313867e4
-- title:
--   Pf14: e D apply
-- statement:
--   The Pf14 construction uses the e D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L20-L23

import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
import Definitions.hex_7b.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EDelApply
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
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] {r : ℕ} (F : Frames n' r)

theorem Formalism.MainNotions.Pf14.eD_apply (s : ℤ) (t : Fin n') : eD p n' F s t =
    ∑ l : Fin r, if t = posOf n' (Arow F s l.val) then p ^ (s - Arow F s l.val).toNat else 0 := by sorry

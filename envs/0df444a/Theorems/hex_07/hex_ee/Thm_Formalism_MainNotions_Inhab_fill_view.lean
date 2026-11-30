-- Prove2me | Theorems.hex_07.hex_ee.Thm_Formalism_MainNotions_Inhab_fill_view
-- name    : Formalism.MainNotions.Inhab.fill_view
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:07:30.444244+00:00
-- url     : https://prove2.me/theorems/07eea6c5-219c-56d2-aa9e-b971117abd28
-- title:
--   Inhab: fill view
-- statement:
--   The Inhab construction uses the fill view property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L31-L31

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)

theorem Formalism.MainNotions.Inhab.fill_view (j : ℕ) (z : Bool × G.HH D) : G.fill X b j z = GC.fill (viewX X) b j z := by sorry

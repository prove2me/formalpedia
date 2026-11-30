-- Prove2me | Theorems.hex_03.hex_e9.Thm_Formalism_MainNotions_Inhab_ioP_viewX
-- name    : Formalism.MainNotions.Inhab.ioP_viewX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:07:56.543369+00:00
-- url     : https://prove2.me/theorems/03e9bf66-44af-5d59-a932-9c4e9492f0b9
-- title:
--   Inhab: io P view X
-- statement:
--   The Inhab construction uses the io P view X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L39-L39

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

theorem Formalism.MainNotions.Inhab.ioP_viewX (p : ℕ) : G.ioP X K a b p = GC.ioP (viewX X) K a b p := by sorry

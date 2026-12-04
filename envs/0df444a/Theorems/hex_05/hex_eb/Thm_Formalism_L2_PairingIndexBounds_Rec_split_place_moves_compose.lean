-- Prove2me | Theorems.hex_05.hex_eb.Thm_Formalism_L2_PairingIndexBounds_Rec_split_place_moves_compose
-- name    : Formalism.L2.PairingIndexBounds.Rec.split_place_moves_compose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:51.430663+00:00
-- url     : https://prove2.me/theorems/05eb565b-58cb-5bf4-8e39-9954664aa3ee
-- title:
--   Rec: split place moves compose
-- statement:
--   The Rec construction uses the split place moves compose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/Outright.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/Outright.lean#L11-L12

import Definitions.hex_f8.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_ModelXiOfParts
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_9e.hex_c3.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Outright
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec

theorem Formalism.L2.PairingIndexBounds.Rec.split_place_moves_compose (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.movesCompose D := by sorry

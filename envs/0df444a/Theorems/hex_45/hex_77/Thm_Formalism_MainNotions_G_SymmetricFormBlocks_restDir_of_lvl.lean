-- Prove2me | Theorems.hex_45.hex_77.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDir_of_lvl
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restDir_of_lvl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:42.757845+00:00
-- url     : https://prove2.me/theorems/4577e72a-b016-53ba-b040-6058aaaae3f0
-- title:
--   Symmetric Form Blocks: rest Dir of lvl
-- statement:
--   The Symmetric Form Blocks construction uses the rest Dir of lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDirOfLvl.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDirOfLvl.lean#L9-L10

import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : Formalism.MainNotions.flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restDir_of_lvl (h : RestLvlDim C0 CE1 CE2 X) : RestDir C0 CE1 CE2 X := by sorry

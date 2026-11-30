-- Prove2me | Theorems.hex_35.hex_52.Thm_Formalism_MainNotions_LocalSituation_classMapInjectiveBijectiveNorms_of_aux6
-- name    : Formalism.MainNotions.LocalSituation.classMapInjectiveBijectiveNorms_of_aux6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:08:32.519448+00:00
-- url     : https://prove2.me/theorems/3552e885-7ae8-5297-a51d-1de15a2e1eb5
-- title:
--   Local Situation: class Map Injective Bijective Norms of aux6
-- statement:
--   The Local Situation construction uses the class Map Injective Bijective Norms of aux6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ClassMapInjectiveBijectiveNorms.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ClassMapInjectiveBijectiveNorms.lean#L14-L16

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalSituation
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LocalSituation.classMapInjectiveBijectiveNorms_of_aux6 {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : Conclusion6 D HW F) : ClassMapInjectiveBijectiveNorms D HW F := by sorry

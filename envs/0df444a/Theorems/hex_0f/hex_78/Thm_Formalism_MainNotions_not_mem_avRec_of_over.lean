-- Prove2me | Theorems.hex_0f.hex_78.Thm_Formalism_MainNotions_not_mem_avRec_of_over
-- name    : Formalism.MainNotions.not_mem_avRec_of_over
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:01.527122+00:00
-- url     : https://prove2.me/theorems/0f78c6c1-664a-550d-a046-439773b86476
-- title:
--   Main Notions: not mem av Rec of over
-- statement:
--   The Main Notions construction uses the not mem av Rec of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L171-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L171-L188

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.not_mem_avRec_of_over {D : D7} {v : PlE D.host} {p : ℕ} (hp : p.Prime) (hpav : p ∉ avPrimes D)
    (hv : v ∈ placesOver D.host.E p) : v ∉ AvRec D := by sorry

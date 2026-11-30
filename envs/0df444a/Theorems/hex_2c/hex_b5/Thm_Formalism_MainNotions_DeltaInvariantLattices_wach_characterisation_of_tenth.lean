-- Prove2me | Theorems.hex_2c.hex_b5.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_characterisation_of_tenth
-- name    : Formalism.MainNotions.DeltaInvariantLattices.wach_characterisation_of_tenth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:28:41.013067+00:00
-- url     : https://prove2.me/theorems/2cb5aa60-7d89-5675-bb7c-a4d16029fd13
-- title:
--   Delta Invariant Lattices: wach characterisation of tenth
-- statement:
--   The Delta Invariant Lattices construction uses the wach characterisation of tenth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L125-L126

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.DeltaInvariantLattices.wach_characterisation_of_tenth {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : product_first_zeroth_parts D HW F) : WachCharacterisation D HW F := by sorry

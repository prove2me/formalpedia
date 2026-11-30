-- Prove2me | Theorems.hex_41.hex_9a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_complete_of_pow
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.OL.complete_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:17.59995+00:00
-- url     : https://prove2.me/theorems/419aa191-252d-5449-a4d4-8dce3d48935a
-- title:
--   OL: complete of pow
-- statement:
--   The OL construction uses the complete of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L10-L16

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.OL
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing

theorem Formalism.MainNotions.CrystallineLiftingInputs.OL.complete_of_pow {R : Type*} [CommRing R] (J : Ideal R) {n : ℕ} (hn : 0 < n)
    (h : IsAdicComplete (J ^ n) R) : IsAdicComplete J R := by sorry

-- Prove2me | Theorems.hex_14.hex_6a.Thm_DualFramesAlt_SatDVR_exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing
-- name    : DualFramesAlt.SatDVR.exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:27.47368+00:00
-- url     : https://prove2.me/theorems/146a5bf9-9e9e-4583-bf67-c61f0fbdefd7
-- title:
--   Sat DVR: exists is Compl finrank add of saturated of is Principal Ideal Ring
-- statement:
--   The Sat DVR construction uses the exists is Compl finrank add of saturated of is Principal Ideal Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L121-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L121-L131

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR

theorem DualFramesAlt.SatDVR.exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {r : ℕ} (L' : Submodule O (Fin r → O))
    (hsat : ∀ (a : O) (x : Fin r → O), a ≠ 0 → a • x ∈ L' → x ∈ L') :
    ∃ L₂ : Submodule O (Fin r → O), IsCompl L' L₂ ∧
      Module.finrank O L₂ + Module.finrank O L' = r := by sorry

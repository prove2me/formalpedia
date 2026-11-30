-- Prove2me | Theorems.hex_1f.hex_f0.Thm_Formalism_MainNotions_EmbeddingTypes_cloud_sign
-- name    : Formalism.MainNotions.EmbeddingTypes.cloud_sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:06:03.361172+00:00
-- url     : https://prove2.me/theorems/1ff05687-efee-59db-b197-4c7b81392017
-- title:
--   Embedding Types: cloud sign
-- statement:
--   The Embedding Types construction uses the cloud sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L522-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L522-L526

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes

theorem Formalism.MainNotions.EmbeddingTypes.cloud_sign (sgn : ℤ) (C : Finset ℤ) (s : ℚ) (hs : 0 < s)
    (h : ∀ a ∈ C, s ≤ ((sgn * a : ℤ) : ℚ)) : ∀ a ∈ C, 0 < sgn * a := by sorry

-- Prove2me | Theorems.hex_0e.hex_85.Thm_GlobalTheory_StarNormBound_rat_mem
-- name    : GlobalTheory.StarNormBound.rat_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:12:48.406573+00:00
-- url     : https://prove2.me/theorems/0e850261-8dc4-5f5a-af7d-4642504e7814
-- title:
--   Star Norm Bound: rat mem
-- statement:
--   The Star Norm Bound construction uses the rat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L49-L51

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)

theorem GlobalTheory.StarNormBound.rat_mem {q : ℚ} (hq : 0 ≤ q) : (q : E) ∈ normSums σ := by sorry

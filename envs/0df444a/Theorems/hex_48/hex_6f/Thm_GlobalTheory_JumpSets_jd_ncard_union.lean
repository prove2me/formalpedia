-- Prove2me | Theorems.hex_48.hex_6f.Thm_GlobalTheory_JumpSets_jd_ncard_union
-- name    : GlobalTheory.JumpSets.jd_ncard_union
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:48:25.523513+00:00
-- url     : https://prove2.me/theorems/486f45b6-e94d-5f29-91c6-6d10f6805306
-- title:
--   Jump Sets: jd ncard union
-- statement:
--   The Jump Sets construction uses the jd ncard union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L754-L779
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L754-L779

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}

theorem GlobalTheory.JumpSets.jd_ncard_union {n₁ n₂ : ℕ} (f : Fin n₁ → ℚ) (g : Fin n₂ → ℚ) (hf : Function.Injective f)
    (hg : Function.Injective g) (p : Fin n₂ → Prop) [DecidablePred p]
    (hfg : ∀ a b, f a ≠ g b) (S : Set ℚ)
    (hS : ∀ q, q ∈ S ↔ (∃ a, q = f a) ∨ ∃ b, p b ∧ q = g b) :
    S.ncard = n₁ + (Finset.univ.filter p).card := by sorry

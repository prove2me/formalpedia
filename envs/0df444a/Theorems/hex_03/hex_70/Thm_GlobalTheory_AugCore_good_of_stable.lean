-- Prove2me | Theorems.hex_03.hex_70.Thm_GlobalTheory_AugCore_good_of_stable
-- name    : GlobalTheory.AugCore.good_of_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:51.47425+00:00
-- url     : https://prove2.me/theorems/0370a912-66f1-50c9-b56f-e4804161b5da
-- title:
--   Aug Core: good of stable
-- statement:
--   The Aug Core construction uses the good of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L135-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L135-L184

import Mathlib
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationSpanEqIdOnIrreducibleStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.AugCore.good_of_stable (S : Γ →* Matrix (Fin 3) (Fin 3) K) [IsAlgClosed K]
    (B : LinearMap.BilinForm K (Fin 3 → K)) (hB : B.Nondegenerate)
    (hinv : ∀ g v w, B (S g *ᵥ v) (S g *ᵥ w) = B v w)
    (hfix : ∀ v : Fin 3 → K, (∀ g, S g *ᵥ v = v) → v = 0)
    (hiso : ∀ y : Fin 3 → K, y ≠ 0 → (∀ g, ∃ c : K, S g *ᵥ y = c • y) → B y y ≠ 0) :
    ∀ n, ∀ P : Submodule K (Fin 3 → K), Stable S P → Module.finrank K P = n → Good S P := by sorry

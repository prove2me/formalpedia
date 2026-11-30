-- Prove2me | Theorems.hex_2f.hex_2d.Thm_UpperTheory_V_K_cardRed
-- name    : UpperTheory.V.K.cardRed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:55.259317+00:00
-- url     : https://prove2.me/theorems/2f2dfd09-988e-53f2-a3e1-c161ec81a8a9
-- title:
--   K: card Red
-- statement:
--   The K construction uses the card Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/CardRed.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/CardRed.lean#L8-L30

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_8e.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardKill
import Definitions.hex_37.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit

theorem UpperTheory.V.K.cardRed :
    ∀ (l : ℕ) [Fact l.Prime] (K : Type) [AddCommGroup K] [Module ℤ_[l] K] [Finite K] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (p : K →ₗ[ℤ_[l]] X) (h : K →ₗ[ℤ_[l]] W) (c : ℕ), Function.Surjective p → (∀ x, h x = 0 → (l : ℤ_[l]) ^ c • x = 0) → Nat.card X ≤ Nat.card (X ⧸ lpow l X 1) ^ c * Nat.card (LinearMap.range h) := by sorry

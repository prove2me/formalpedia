-- Prove2me | Theorems.hex_03.hex_1f.Thm_GlobalTheory_PadicCocycleLift_IsCocycleThree_cancel
-- name    : GlobalTheory.PadicCocycleLift.IsCocycleThree.cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:23.955092+00:00
-- url     : https://prove2.me/theorems/031f4b28-e7b5-51ad-acb4-2e21e7dd0d52
-- title:
--   Is Cocycle Three: cancel
-- statement:
--   The Is Cocycle Three construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModLThreeCocycleCondition.lean#L69-L75

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_50.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicCocycleLift
variable {l : ℕ} [Fact l.Prime]
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.PadicCocycleLift.IsCocycleThree.cancel {χ : Γ → ℤ_[l]} {c c' : Γ × Γ × Γ → ℤ_[l]} (hc : IsCocycleThree χ c)
    {a : ℤ_[l]} (ha : a ≠ 0) (e : ∀ p, c p = a * c' p) : IsCocycleThree χ c' := by sorry

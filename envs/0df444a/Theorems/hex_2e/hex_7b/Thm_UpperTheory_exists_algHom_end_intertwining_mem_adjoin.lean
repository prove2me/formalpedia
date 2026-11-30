-- Prove2me | Theorems.hex_2e.hex_7b.Thm_UpperTheory_exists_algHom_end_intertwining_mem_adjoin
-- name    : UpperTheory.exists_algHom_end_intertwining_mem_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:59.989508+00:00
-- url     : https://prove2.me/theorems/2e7b5d88-2b87-557f-b305-60fd4a83e3fe
-- title:
--   Upper Theory: exists alg Hom end intertwining mem adjoin
-- statement:
--   The Upper Theory construction uses the exists alg Hom end intertwining mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsAlgHomEndIntertwiningMemAdjoin.lean#L49-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsAlgHomEndIntertwiningMemAdjoin.lean#L49-L106

import Mathlib
import Definitions.hex_01.hex_6a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsAlgHomEndIntertwiningMemAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators

theorem UpperTheory.exists_algHom_end_intertwining_mem_adjoin :
    ∀ (S X : Type) [AddCommGroup S] [Module ℂ S] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ S] [FiniteDimensional ℂ X] [Nontrivial S] (M : Set (S →ₗ[ℂ] X)) (P : Set (Module.End ℂ S × Module.End ℂ X)), (⨆ f ∈ M, LinearMap.range f) = ⊤ → (∀ p ∈ P, ∀ f ∈ M, p.2 ∘ₗ f = f ∘ₗ p.1) → (∀ x : S, x ≠ 0 → Submodule.span ℂ {y | ∃ p ∈ P, y = p.1 x} = ⊤) → ∃ c : Module.End ℂ S →ₐ[ℂ] Module.End ℂ X, (∀ t, ∀ f ∈ M, c t ∘ₗ f = f ∘ₗ t) ∧ ∀ t, c t ∈ Algebra.adjoin ℂ (Prod.snd '' P) := by sorry

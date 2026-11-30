-- Prove2me | Theorems.hex_13.hex_93.Thm_GlobalTheory_T_hecke_acts_by_scalar_commutative
-- name    : GlobalTheory.T.hecke_acts_by_scalar_commutative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:27.681467+00:00
-- url     : https://prove2.me/theorems/139390bd-4b58-513b-90bd-c95f78790942
-- title:
--   T: hecke acts by scalar commutative
-- statement:
--   The T construction uses the hecke acts by scalar commutative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeActsByScalarCommutativeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeActsByScalarCommutativeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutative
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_4a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_acts_by_scalar_commutative : ∀ (G : Type) [Group G] (K : Subgroup G), IsCommensurated K → (∀ f₁ ∈ Hecke ℂ K, ∀ f₂ ∈ Hecke ℂ K, conv K f₁ f₂ = conv K f₂ f₁) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), ρ.IsIrreducible → FiniteDimensional ℂ (fixed ρ K) → ∀ h ∈ Hecke ℂ K, ∃ c : ℂ, ∀ x ∈ fixed ρ K, heckeVec ρ K h x = c • x := by sorry

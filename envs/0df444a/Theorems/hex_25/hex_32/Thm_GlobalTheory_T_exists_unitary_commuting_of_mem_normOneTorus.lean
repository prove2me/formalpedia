-- Prove2me | Theorems.hex_25.hex_32.Thm_GlobalTheory_T_exists_unitary_commuting_of_mem_normOneTorus
-- name    : GlobalTheory.T.exists_unitary_commuting_of_mem_normOneTorus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:03.094366+00:00
-- url     : https://prove2.me/theorems/25327b09-02dc-58ed-b1f6-70db07beca01
-- title:
--   T: exists unitary commuting of mem norm One Torus
-- statement:
--   The T construction uses the exists unitary commuting of mem norm One Torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCommutingOfMemNormOneTorusStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCommutingOfMemNormOneTorusStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCommutingOfMemNormOneTorus
import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCommutingOfMemNormOneTorusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unitary_commuting_of_mem_normOneTorus : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E) (B : GlobalTheory.UnitLemma.InvAlg K) (u x : B.A) (n : ℕ) (γ : GLw n w) (ψ : B.A ≃+ (Fin n → w.adicCompletion E)), IsModelMap w e B u x γ ψ → ∀ s ∈ B.T, ∃ h : GLw n w, h ∈ UL n w ∧ h * γ = γ * h ∧ ∀ y, ψ ((s : B.A) * y) = h.val *ᵥ ψ y := by sorry

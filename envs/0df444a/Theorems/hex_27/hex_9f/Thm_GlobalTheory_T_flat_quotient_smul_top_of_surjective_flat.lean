-- Prove2me | Theorems.hex_27.hex_9f.Thm_GlobalTheory_T_flat_quotient_smul_top_of_surjective_flat
-- name    : GlobalTheory.T.flat_quotient_smul_top_of_surjective_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:28.23521+00:00
-- url     : https://prove2.me/theorems/279f6d91-a8a7-4d36-86dc-4ff15eef2317
-- title:
--   T: flat quotient smul top of surjective flat
-- statement:
--   The T construction uses the flat quotient smul top of surjective flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatQuotientSmulTopOfSurjectiveFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatQuotientSmulTopOfSurjectiveFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlat
import Mathlib
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_quotient_smul_top_of_surjective_flat : ∀ (P R₁ B B₁ : Type) [CommRing P] [CommRing R₁] [CommRing B] [CommRing B₁] [Algebra P B] (f₁ : P →+* R₁) (a₁ : R₁ →+* B₁) (c₁ : B →+* B₁), Function.Surjective f₁ → Function.Surjective c₁ → c₁.comp (algebraMap P B) = a₁.comp f₁ → RingHom.ker c₁ = (RingHom.ker f₁).map (algebraMap P B) → a₁.Flat → Module.Flat (P ⧸ RingHom.ker f₁) (B ⧸ (RingHom.ker f₁ • ⊤ : Submodule P B)) := by sorry

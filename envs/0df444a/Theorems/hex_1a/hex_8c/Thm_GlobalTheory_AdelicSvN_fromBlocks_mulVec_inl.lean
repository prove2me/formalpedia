-- Prove2me | Theorems.hex_1a.hex_8c.Thm_GlobalTheory_AdelicSvN_fromBlocks_mulVec_inl
-- name    : GlobalTheory.AdelicSvN.fromBlocks_mulVec_inl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:29.356367+00:00
-- url     : https://prove2.me/theorems/1a8cdd13-ea71-505a-9687-87e7bba212c8
-- title:
--   Adelic Sv N: from Blocks mul Vec inl
-- statement:
--   The Adelic Sv N construction uses the from Blocks mul Vec inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L11-L14

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AdelicSvN

theorem GlobalTheory.AdelicSvN.fromBlocks_mulVec_inl {F : Type} [Field F] {κ : Type} [Fintype κ]
    (A B C D : Matrix κ κ F) (v : κ ⊕ κ → F) :
    (Matrix.fromBlocks A B C D *ᵥ v) ∘ Sum.inl = A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr) := by sorry

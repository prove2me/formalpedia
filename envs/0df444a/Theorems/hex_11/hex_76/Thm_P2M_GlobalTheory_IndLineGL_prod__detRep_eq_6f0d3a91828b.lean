-- Prove2me | Theorems.hex_11.hex_76.Thm_P2M_GlobalTheory_IndLineGL_prod__detRep_eq_6f0d3a91828b
-- name    : P2M_GlobalTheory_IndLineGL_prod__detRep_eq_6f0d3a91828b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:39.30488+00:00
-- url     : https://prove2.me/theorems/11760301-15da-53e8-a2a4-991109d970c5
-- title:
--   P2 M Global Theory Ind Line GL prod  det Rep eq 6f0d3a91828b: P2 M Global Theory Ind Line GL prod  det Rep eq 6f0d3a91828b
-- statement:
--   The P2 M Global Theory Ind Line GL prod  det Rep eq 6f0d3a91828b construction uses the P2 M Global Theory Ind Line GL prod  det Rep eq 6f0d3a91828b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L45-L46

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_IndLineGL_prod__detRep_eq_6f0d3a91828b (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) :
    prod₂ (detRep (Fin a) α₀) (detRep (Fin a') β₀) = parInd (two (stdSum rfl)) (detPair k a a' α₀ β₀) := by sorry

alias «GlobalTheory».«IndLineGL».«prod₂_detRep_eq» := P2M_GlobalTheory_IndLineGL_prod__detRep_eq_6f0d3a91828b

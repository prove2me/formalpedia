-- Prove2me | Theorems.hex_31.hex_81.Thm_P2M_GlobalTheory_K5_KummerCup_coef_int__3195384eac38
-- name    : P2M_GlobalTheory_K5_KummerCup_coef_int__3195384eac38
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:32:28.91148+00:00
-- url     : https://prove2.me/theorems/3181a78c-3cac-5692-83f9-25ce10a57ac7
-- title:
--   P2 M Global Theory K5 Kummer Cup coef int  3195384eac38: P2 M Global Theory K5 Kummer Cup coef int  3195384eac38
-- statement:
--   The P2 M Global Theory K5 Kummer Cup coef int  3195384eac38 construction uses the P2 M Global Theory K5 Kummer Cup coef int  3195384eac38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HodgeTateCupKummerClassesEqDlogDeterminant.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HodgeTateCupKummerClassesEqDlogDeterminant.lean#L178-L181

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_a0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevelStatement
import Definitions.hex_6c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCupProductCongruenceStatement
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.KummerCup
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_KummerCup_coef_int__3195384eac38 {T : Tower p Ω} {n : ℕ} {ι : On p n →ₐ[O0 p] Ω} (hι : IsEmb T n ι)
    (c : ℕ) (α : On p n) : IsInt p ((p : Ω) ^ c * ι α) := by sorry

alias «GlobalTheory».«K5».«KummerCup».«coef_int'» := P2M_GlobalTheory_K5_KummerCup_coef_int__3195384eac38

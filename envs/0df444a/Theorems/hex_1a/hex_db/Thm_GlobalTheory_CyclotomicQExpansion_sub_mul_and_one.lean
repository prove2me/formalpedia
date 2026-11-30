-- Prove2me | Theorems.hex_1a.hex_db.Thm_GlobalTheory_CyclotomicQExpansion_sub_mul_and_one
-- name    : GlobalTheory.CyclotomicQExpansion.sub_mul_and_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:36:29.983379+00:00
-- url     : https://prove2.me/theorems/1adb4e6f-4296-40dc-a34d-68a9ca620044
-- title:
--   Cyclotomic QExpansion: sub mul and one
-- statement:
--   The Cyclotomic QExpansion construction uses the sub mul and one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L94-L103

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion

theorem GlobalTheory.CyclotomicQExpansion.sub_mul_and_one : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (a b d : ℚ), 0 < a / d →
    ∀ φ ψ : HahnSeries ℚ Ω,
  sub ε a b d (φ * ψ) = sub ε a b d φ * sub ε a b d ψ ∧ sub ε a b d 1 = 1 := by sorry

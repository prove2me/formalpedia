-- Prove2me | Theorems.hex_44.hex_c4.Thm_GlobalTheory_VolBr_encard_finset_le_pow_mul
-- name    : GlobalTheory.VolBr.encard_finset_le_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:00.404652+00:00
-- url     : https://prove2.me/theorems/44c4724c-f1dd-545b-9421-c736b012015d
-- title:
--   Vol Br: encard finset le pow mul
-- statement:
--   The Vol Br construction uses the encard finset le pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L59-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L59-L130

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallLePowMulSmaller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.encard_finset_le_pow_mul {G : Type} [AddCommGroup G] [IsAddTorsionFree G] (Λ : AddSubgroup G)
    (B : ℝ → Set G) (hB : IsBallFam Λ B) (R : ℝ) (q r : ℕ) (hq : 0 < q)
    (hr : ∀ (n : ℕ) (e : Fin n → G), LinearIndependent ℤ e → (∀ j, e j ∈ B R) → n ≤ r)
    (T : Finset G) (hT : (T : Set G) ⊆ B R) :
    (T : Set G).encard ≤ ((q ^ r : ℕ) : ℕ∞) * (B (2 * R / q)).encard := by sorry

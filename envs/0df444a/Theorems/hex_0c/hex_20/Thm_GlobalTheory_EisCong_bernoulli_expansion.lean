-- Prove2me | Theorems.hex_0c.hex_20.Thm_GlobalTheory_EisCong_bernoulli_expansion
-- name    : GlobalTheory.EisCong.bernoulli_expansion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:53:44.823738+00:00
-- url     : https://prove2.me/theorems/0c209e00-f824-4d6f-8b7f-5ea5c70c80d2
-- title:
--   Eis Cong: bernoulli expansion
-- statement:
--   The Eis Cong construction uses the bernoulli expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L148-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L148-L179

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EisCong.bernoulli_expansion (hp2 : p ≠ 2) (n m : ℕ) (a : ℤ) :
    ∃ y ∈ pInt p K, ((p : K) ^ (n + 1)) ^ (m + 1) *
        (((Polynomial.bernoulli (m + 2)).eval ((a : ℚ) / (p : ℚ) ^ (n + 1)) / ((m + 2 : ℕ) : ℚ) : ℚ) : K) =
      (a : K) ^ (m + 2) / (((m : K) + 2) * (p : K) ^ (n + 1)) - (a : K) ^ (m + 1) / 2 + (p : K) ^ n * y := by sorry

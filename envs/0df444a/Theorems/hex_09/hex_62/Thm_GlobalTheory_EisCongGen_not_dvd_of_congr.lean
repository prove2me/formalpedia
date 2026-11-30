-- Prove2me | Theorems.hex_09.hex_62.Thm_GlobalTheory_EisCongGen_not_dvd_of_congr
-- name    : GlobalTheory.EisCongGen.not_dvd_of_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:22.099797+00:00
-- url     : https://prove2.me/theorems/0962b601-3db8-5fd5-821a-eb5c10fe81a7
-- title:
--   Eis Cong Gen: not dvd of congr
-- statement:
--   The Eis Cong Gen construction uses the not dvd of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L96-L108

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EisCongGen.not_dvd_of_congr {N : ℕ} (hpN : ¬ p ∣ N) (n : ℕ) {a α : ℤ} (h0 : 0 < α) (h1 : α < (p : ℤ) ^ (n + 1))
    (ha : a ≡ N * α [ZMOD (p : ℤ) ^ (n + 1)]) : ¬ ((p : ℤ) ^ (n + 1) ∣ a) := by sorry

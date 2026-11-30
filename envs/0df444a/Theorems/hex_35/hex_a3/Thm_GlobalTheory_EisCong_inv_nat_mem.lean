-- Prove2me | Theorems.hex_35.hex_a3.Thm_GlobalTheory_EisCong_inv_nat_mem
-- name    : GlobalTheory.EisCong.inv_nat_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:29.610813+00:00
-- url     : https://prove2.me/theorems/35a397d0-06c8-401c-903d-5d4d03468247
-- title:
--   Eis Cong: inv nat mem
-- statement:
--   The Eis Cong construction uses the inv nat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L36-L40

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

theorem GlobalTheory.EisCong.inv_nat_mem {m : ℕ} (h : ¬ p ∣ m) : (m : K)⁻¹ ∈ pInt p K := by sorry

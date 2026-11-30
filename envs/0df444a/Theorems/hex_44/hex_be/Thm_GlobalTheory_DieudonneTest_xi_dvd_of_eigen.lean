-- Prove2me | Theorems.hex_44.hex_be.Thm_GlobalTheory_DieudonneTest_xi_dvd_of_eigen
-- name    : GlobalTheory.DieudonneTest.xi_dvd_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:59.1772+00:00
-- url     : https://prove2.me/theorems/44be4988-19d5-5763-8692-b06c1d9a1a49
-- title:
--   Dieudonne Test: xi dvd of eigen
-- statement:
--   The Dieudonne Test construction uses the xi dvd of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L24-L26

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.DieudonneTest.xi_dvd_of_eigen {ε : PreTilt O p} {a : Ainf p O}
    (h : WittVector.frobenius a = WittVector.frobenius (xi ε) * a) : xi ε ∣ a := by sorry

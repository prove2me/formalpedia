-- Prove2me | Theorems.hex_12.hex_5c.Thm_GlobalTheory_PsChar_det_succ_eq_sub_sum_updateRow
-- name    : GlobalTheory.PsChar.det_succ_eq_sub_sum_updateRow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:56.058805+00:00
-- url     : https://prove2.me/theorems/125cd98f-2e76-5baa-9f8b-bae9854776c9
-- title:
--   Ps Char: det succ eq sub sum update Row
-- statement:
--   The Ps Char construction uses the det succ eq sub sum update Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L8-L30

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetSuccEqSubSumUpdateRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
open Matrix

theorem GlobalTheory.PsChar.det_succ_eq_sub_sum_updateRow {A : Type*} [CommRing A] {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    N.det = N 0 0 * (N.submatrix Fin.succ Fin.succ).det -
      ∑ c : Fin m, N c.succ 0 * ((N.submatrix Fin.succ Fin.succ).updateRow c (fun b => N 0 b.succ)).det := by sorry

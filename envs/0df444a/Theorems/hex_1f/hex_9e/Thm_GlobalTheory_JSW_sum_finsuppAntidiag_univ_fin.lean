-- Prove2me | Theorems.hex_1f.hex_9e.Thm_GlobalTheory_JSW_sum_finsuppAntidiag_univ_fin
-- name    : GlobalTheory.JSW.sum_finsuppAntidiag_univ_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:19:31.570784+00:00
-- url     : https://prove2.me/theorems/1f9eb392-aed4-5e73-b2c3-382f53437702
-- title:
--   JSW: sum finsupp Antidiag univ fin
-- statement:
--   The JSW construction uses the sum finsupp Antidiag univ fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L10-L18

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.sum_finsuppAntidiag_univ_fin {M : Type*} [AddCommMonoid M] {m : ℕ} (d : ℕ)
    (F : (Fin m → ℕ) → M) :
    ∑ l ∈ finsuppAntidiag (univ : Finset (Fin m)) d, F l =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m d, F k := by sorry

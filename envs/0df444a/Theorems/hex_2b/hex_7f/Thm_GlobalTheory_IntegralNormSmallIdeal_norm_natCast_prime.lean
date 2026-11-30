-- Prove2me | Theorems.hex_2b.hex_7f.Thm_GlobalTheory_IntegralNormSmallIdeal_norm_natCast_prime
-- name    : GlobalTheory.IntegralNormSmallIdeal.norm_natCast_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:36.625567+00:00
-- url     : https://prove2.me/theorems/2b7f80fe-c8ee-41c6-b082-bb14770ae5cb
-- title:
--   Integral Norm Small Ideal: norm nat Cast prime
-- statement:
--   The Integral Norm Small Ideal construction uses the norm nat Cast prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L16-L21

import Mathlib
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormSmallIdeal
open NumberField

theorem GlobalTheory.IntegralNormSmallIdeal.norm_natCast_prime {l : ℕ} [Fact (Nat.Prime l)] :
    ‖((l : ℕ) : PadicAlgCl l)‖ < 1 := by sorry

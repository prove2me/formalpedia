-- Prove2me | Theorems.hex_04.hex_7b.Thm_GlobalTheory_IntegralCoefficientNormBound_coeff_norm_le_one
-- name    : GlobalTheory.IntegralCoefficientNormBound.coeff_norm_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:25.938818+00:00
-- url     : https://prove2.me/theorems/047b2b1c-9ee3-44b6-b0d7-cfed85dca198
-- title:
--   Integral Coefficient Norm Bound: coeff norm le one
-- statement:
--   The Integral Coefficient Norm Bound construction uses the coeff norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOne.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOne.lean#L7-L12

import Mathlib
import Definitions.hex_b9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralCoefficientNormBound
open Polynomial

theorem GlobalTheory.IntegralCoefficientNormBound.coeff_norm_le_one (l : ℕ) [Fact (Nat.Prime l)] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by sorry

-- Prove2me | Theorems.hex_35.hex_23.Thm_GlobalTheory_PowEqOneValuation_eq_of_pow_eq_one_of_valuation_sub_lt_one
-- name    : GlobalTheory.PowEqOneValuation.eq_of_pow_eq_one_of_valuation_sub_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:03.114111+00:00
-- url     : https://prove2.me/theorems/35237d4b-4c33-484b-94e5-cf3a3754cd45
-- title:
--   Pow Eq One Valuation: eq of pow eq one of valuation sub lt one
-- statement:
--   The Pow Eq One Valuation construction uses the eq of pow eq one of valuation sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L24-L58

import Mathlib
import Definitions.hex_bb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPowEqOneOfValuationSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowEqOneValuation

theorem GlobalTheory.PowEqOneValuation.eq_of_pow_eq_one_of_valuation_sub_lt_one {Ω : Type u_1} [inst : Field Ω]
    (A : ValuationSubring Ω) (m : ℕ) {ζ ζ' : Ω} (h1 : ζ ^ m = 1) (h2 : ζ' ^ m = 1)
    (hm : ¬ A.valuation (m : Ω) < 1) (h : A.valuation (ζ - ζ') < 1) : ζ = ζ' := by sorry

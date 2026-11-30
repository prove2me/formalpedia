-- Prove2me | Theorems.hex_36.hex_ae.Thm_GlobalTheory_PowEqOneValuation_val_one_sub_pow_lt
-- name    : GlobalTheory.PowEqOneValuation.val_one_sub_pow_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:55:42.185802+00:00
-- url     : https://prove2.me/theorems/36ae8a81-d3d9-54cf-854f-85fb2bfe27c1
-- title:
--   Pow Eq One Valuation: val one sub pow lt
-- statement:
--   The Pow Eq One Valuation construction uses the val one sub pow lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L12-L22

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

theorem GlobalTheory.PowEqOneValuation.val_one_sub_pow_lt {Ω Γ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) {u : Ω} (hu : v u = 1) (h : v (1 - u) < 1) (i : ℕ) :
    v (1 - u ^ i) < 1 := by sorry

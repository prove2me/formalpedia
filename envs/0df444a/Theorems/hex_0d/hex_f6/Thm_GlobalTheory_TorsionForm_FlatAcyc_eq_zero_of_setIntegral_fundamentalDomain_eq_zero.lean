-- Prove2me | Theorems.hex_0d.hex_f6.Thm_GlobalTheory_TorsionForm_FlatAcyc_eq_zero_of_setIntegral_fundamentalDomain_eq_zero
-- name    : GlobalTheory.TorsionForm.FlatAcyc.eq_zero_of_setIntegral_fundamentalDomain_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:23.321803+00:00
-- url     : https://prove2.me/theorems/0df62bd4-593a-5dac-8a7a-325224fb9681
-- title:
--   Flat Acyc: eq zero of set Integral fundamental Domain eq zero
-- statement:
--   The Flat Acyc construction uses the eq zero of set Integral fundamental Domain eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfSetIntegralFundamentalDomainEqZero.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfSetIntegralFundamentalDomainEqZero.lean#L8-L31

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.eq_zero_of_setIntegral_fundamentalDomain_eq_zero :
    ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g)), IsLat M → MeasurableSet D →
      IsAddFundamentalDomain M.toAddSubgroup D volume → ∀ q : Fl g → ℝ, Continuous q →
      (∀ x, 0 ≤ q x) → (∀ l ∈ M, ∀ x, q (x + l) = q x) → IntegrableOn q D →
      ∫ x in D, q x = 0 → ∀ x, q x = 0 := by sorry

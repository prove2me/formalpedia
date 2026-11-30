-- Prove2me | Theorems.hex_04.hex_d9.Thm_GlobalTheory_NatMultipleIntegral_exists_nat_smul_mem
-- name    : GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:02.158409+00:00
-- url     : https://prove2.me/theorems/04d9e4e2-47b3-5801-986a-4b5df291e948
-- title:
--   Nat Multiple Integral: exists nat smul mem
-- statement:
--   The Nat Multiple Integral construction uses the exists nat smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIsIntegral.lean#L24-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIsIntegral.lean#L24-L56

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMultipleIntegral
open NumberField

theorem GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem (E : Type) [inst : Field E] [NumberField E] (r : ℕ)
    (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E))
    (hΛ : Submodule.span E (↑Λ : Set (Fin r → E)) = ⊤) (v : Fin r → E) :
    ∃ (q : ℕ), (0 : ℕ) < q ∧ (↑q : E) • v ∈ Λ := by sorry

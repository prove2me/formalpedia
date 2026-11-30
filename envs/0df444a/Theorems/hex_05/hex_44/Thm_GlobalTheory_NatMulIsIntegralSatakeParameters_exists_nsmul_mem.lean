-- Prove2me | Theorems.hex_05.hex_44.Thm_GlobalTheory_NatMulIsIntegralSatakeParameters_exists_nsmul_mem
-- name    : GlobalTheory.NatMulIsIntegralSatakeParameters.exists_nsmul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:27.813713+00:00
-- url     : https://prove2.me/theorems/0544a74a-7c77-54ff-b707-061426f19a68
-- title:
--   Nat Mul Is Integral Satake Parameters: exists nsmul mem
-- statement:
--   The Nat Mul Is Integral Satake Parameters construction uses the exists nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsFurther.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsFurther.lean#L17-L46

import Mathlib
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMulIsIntegralSatakeParameters

theorem GlobalTheory.NatMulIsIntegralSatakeParameters.exists_nsmul_mem {E : Type} [Field E] [NumberField E] {N : ℕ}
    (Lb : Submodule (NumberField.RingOfIntegers E) (Fin N → E)) {v : Fin N → E}
    (hv : v ∈ Submodule.span E (↑Lb : Set (Fin N → E))) :
    ∃ n : ℕ, 0 < n ∧ n • v ∈ Lb := by sorry

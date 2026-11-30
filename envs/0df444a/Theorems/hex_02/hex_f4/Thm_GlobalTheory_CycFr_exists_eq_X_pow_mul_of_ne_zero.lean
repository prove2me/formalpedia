-- Prove2me | Theorems.hex_02.hex_f4.Thm_GlobalTheory_CycFr_exists_eq_X_pow_mul_of_ne_zero
-- name    : GlobalTheory.CycFr.exists_eq_X_pow_mul_of_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:51.778442+00:00
-- url     : https://prove2.me/theorems/02f4c7ee-5544-46b4-ae56-75871e9b7772
-- title:
--   Cyc Fr: exists eq X pow mul of ne zero
-- statement:
--   The Cyc Fr construction uses the exists eq X pow mul of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L19-L23

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr

theorem GlobalTheory.CycFr.exists_eq_X_pow_mul_of_ne_zero {O : Type} [CommRing O] {a : O⟦X⟧} (ha : a ≠ 0) :
    ∃ (m : ℕ) (w : O⟦X⟧), a = X ^ m * w ∧ constantCoeff w ≠ 0 := by sorry

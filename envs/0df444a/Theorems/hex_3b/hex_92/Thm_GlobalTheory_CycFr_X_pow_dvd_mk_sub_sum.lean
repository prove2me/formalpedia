-- Prove2me | Theorems.hex_3b.hex_92.Thm_GlobalTheory_CycFr_X_pow_dvd_mk_sub_sum
-- name    : GlobalTheory.CycFr.X_pow_dvd_mk_sub_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:51.719093+00:00
-- url     : https://prove2.me/theorems/3b92e8f4-306b-4c6b-8d4e-e0bc6884c38f
-- title:
--   Cyc Fr: X pow dvd mk sub sum
-- statement:
--   The Cyc Fr construction uses the X pow dvd mk sub sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L60-L64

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

theorem GlobalTheory.CycFr.X_pow_dvd_mk_sub_sum {O : Type} [CommRing O] (c : ℕ → O) (N : ℕ) :
    (X : O⟦X⟧) ^ N ∣ PowerSeries.mk c - ∑ k ∈ Finset.range N, C (c k) * X ^ k := by sorry

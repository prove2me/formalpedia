-- Prove2me | Theorems.hex_3f.hex_92.Thm_GlobalTheory_Pat_unit_mul_pow_of_maximalIdeal_eq_span
-- name    : GlobalTheory.Pat.unit_mul_pow_of_maximalIdeal_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:16.233663+00:00
-- url     : https://prove2.me/theorems/3f929dd2-7b74-52d6-865a-336fa5db24f8
-- title:
--   Pat: unit mul pow of maximal Ideal eq span
-- statement:
--   The Pat construction uses the unit mul pow of maximal Ideal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulPowOfMaximalIdealEqSpan.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulPowOfMaximalIdealEqSpan.lean#L8-L17

import Mathlib
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ProjectionSurjective
import Definitions.hex_37.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqPowMulUnit
import Definitions.hex_5c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulPowOfMaximalIdealEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Pat
open GlobalTheory GlobalTheory.Pat

theorem GlobalTheory.Pat.unit_mul_pow_of_maximalIdeal_eq_span {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {π : S} (hm : maximalIdeal S = Ideal.span {π}) {x : S} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : S), IsUnit u ∧ x = π ^ k * u := by sorry

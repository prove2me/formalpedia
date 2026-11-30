-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.itX_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:11:02.24267+00:00
-- url     : https://prove2.me/submissions/8785daac-aca2-4b8d-8d2b-71255a66288c

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a4.hex_f7.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_pow_mem_pair
import Theorems.hex_4b.hex_60.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt__X_mem_a7c1951d7b45
import Theorems.hex_25.hex_63.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_alg_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (B : Base O) (hl : 1 ≤ B.ℓ) (h : B.E3) (s : ℕ) :
    (⇑B.φ)^[s] X ∈ Ideal.span {B.lc, (X : PowerSeries O) ^ (B.ℓ ^ s)} := by
  induction s with
  | zero => exact Ideal.mem_span_pair.2 ⟨0, 1, by simp⟩
  | succ s ih =>
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 ih
    obtain ⟨c', d', hcd'⟩ := Ideal.mem_span_pair.1 (pow_mem_pair (φX_mem B hl h) (B.ℓ ^ s))
    refine Ideal.mem_span_pair.2 ⟨B.φ c + B.φ d * c', B.φ d * d', ?_⟩
    rw [Function.iterate_succ_apply', ← hcd, map_add, map_mul, map_mul, map_pow, ← hcd']
    have : B.φ B.lc = B.lc := alg_C B.φ _
    rw [this, pow_succ, pow_mul', ← pow_mul]
    ring
end Formalism.ExponentWindows.E.GoodPlacesAlt

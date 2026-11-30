-- Prove2me | solution 1 for GlobalTheory.CodimDual.exact_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:58:06.706187+00:00
-- url     : https://prove2.me/submissions/52040617-6602-4778-93ca-cf518f338ab6

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_a5.hex_3c.Thm_GlobalTheory_CodimDual_loc_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
namespace GlobalTheory.CodimDual
theorem _root_.solution {B : Type} [CommRing B] [IsDedekindDomain B] (Q : Ideal B) [hQ : Q.IsPrime] (h0 : Q ≠ ⊥)
    (s : B) (hsQ : s ∈ Q) (hs : ∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) (e : ℕ) (x a r : B)
    (ha : a ∉ Q) (hr : r ∉ Q) (h : r * x = a * s ^ e) : x ∈ Q ^ e ∧ x ∉ Q ^ (e + 1) := by
  refine ⟨(Ideal.IsPrime.mul_mem_pow Q (a := r) ?_).resolve_left hr, fun hx => ?_⟩
  · rw [h]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hsQ e)
  · have h1 : s ^ e ∈ Q ^ (e + 1) :=
      (Ideal.IsPrime.mul_mem_pow Q (a := a) (h ▸ Ideal.mul_mem_left _ _ hx)).resolve_left ha
    refine (Ideal.pow_succ_lt_pow h0 e).not_ge fun y hy => ?_
    obtain ⟨c', r', hr', e'⟩ := loc_pow Q s hs e y hy
    exact (Ideal.IsPrime.mul_mem_pow Q (a := r') (e' ▸ Ideal.mul_mem_left _ _ h1)).resolve_left hr'
end GlobalTheory.CodimDual

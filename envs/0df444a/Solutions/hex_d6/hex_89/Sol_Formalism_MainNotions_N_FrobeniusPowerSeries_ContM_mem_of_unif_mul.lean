-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_mem_of_unif_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:18.634694+00:00
-- url     : https://prove2.me/submissions/e7cc2271-4712-4efa-90c5-da015c7a17ca

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_13.hex_70.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_cancel_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {G : O⟦X⟧} (hG : IsDist G) (k : ℕ)
    {H : O⟦X⟧} (h : C ϖ ^ k * H ∈ Ideal.span {G, C ϖ ^ (k + 1)}) :
    H ∈ Ideal.span {G, C ϖ} := by
  rw [Ideal.mem_span_pair] at h
  obtain ⟨a, b, hab⟩ := h
  have h2 : C ϖ ^ k * (H - b * C ϖ) = a * G := by linear_combination -hab
  obtain ⟨t, ht⟩ := ContM_cancel_unif hϖ hG k h2
  rw [Ideal.mem_span_pair]
  exact ⟨t, b, by linear_combination -ht⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries

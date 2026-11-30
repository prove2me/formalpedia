-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Cont.mem_of_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:49:26.60045+00:00
-- url     : https://prove2.me/submissions/b1b6265c-819e-4c05-aa8e-d526944ad397

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Theorems.hex_03.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_C_unif_ne_zero
import Theorems.hex_38.hex_69.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_prime_C_unif
import Theorems.hex_ba.hex_71.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_not_C_dvd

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
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Cont
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {g : O⟦X⟧} (hg : IsDist g) (n : ℕ)
    (h : O⟦X⟧) (hm : C ϖ ^ n * h ∈ Ideal.span {g}) : h ∈ Ideal.span {g} := by
  induction n generalizing h with
  | zero => simpa using hm
  | succ n ih =>
    apply ih
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hm
    have hdvd : C ϖ ∣ q * g := ⟨C ϖ ^ n * h, by rw [hq, pow_succ]; ring⟩
    rcases (Cont.prime_C_unif hϖ).2.2 q g hdvd with ⟨q', rfl⟩ | hg'
    · rw [Ideal.mem_span_singleton']
      refine ⟨q', ?_⟩
      have h1 : C ϖ * (q' * g) = C ϖ * (C ϖ ^ n * h) := by
        calc C ϖ * (q' * g) = C ϖ * q' * g := by ring
          _ = C ϖ ^ (n + 1) * h := hq
          _ = C ϖ * (C ϖ ^ n * h) := by ring
      exact mul_left_cancel₀ (Cont.C_unif_ne_zero hϖ) h1
    · exact absurd hg' (Cont.not_C_dvd hϖ hg)
end Cont
end Formalism.MainNotions.N.FrobeniusPowerSeries

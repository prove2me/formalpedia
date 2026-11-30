-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.m1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:30.835301+00:00
-- url     : https://prove2.me/submissions/7b1e8d93-860d-4160-a619-4bb8310df2e8

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Theorems.hex_97.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_enat_le_of_forall
import Theorems.hex_97.hex_05.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_mem_iff_le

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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {g g' : O⟦X⟧} (hg : IsDist g) (hg' : IsDist g') (hdvd : g ∣ g') (f : O⟦X⟧) :
    cont ϖ g' f ≤ cont ϖ g f := by
  apply Cont.enat_le_of_forall
  intro k hk
  have h1 := (Cont.mem_iff_le ϖ g' f k).2 hk
  apply (Cont.mem_iff_le ϖ g f k).1
  refine (Ideal.span_le.2 ?_) h1
  intro x hx
  rcases hx with rfl | rfl
  · exact Ideal.subset_span (by simp)
  · obtain ⟨c, rfl⟩ := hdvd
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
end Formalism.MainNotions.N.FrobeniusPowerSeries

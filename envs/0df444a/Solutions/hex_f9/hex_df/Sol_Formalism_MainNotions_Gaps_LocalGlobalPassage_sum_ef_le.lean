-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.sum_ef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:10.942962+00:00
-- url     : https://prove2.me/submissions/74fd1727-b4bf-4d44-b3a6-f464c47b2678

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_36.hex_21.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_liesOver_under

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K0)) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, v.under (𝓞 K0) = la) :
    ∑ v ∈ T, v.asIdeal.ramificationIdx (𝓞 K0) * v.asIdeal.inertiaDeg (𝓞 K0) ≤ finrank K0 K := by
  classical
  let _ : Fintype (la.asIdeal.primesOver (𝓞 K)) := Fintype.ofFinite _
  have h := Ideal.sum_ramification_inertia_eq_finrank la.asIdeal (𝓞 K)
  rw [← IsFractionRing.finrank_eq (𝓞 K0) K0 (𝓞 K) K,
    Finset.sum_set_coe (la.asIdeal.primesOver (𝓞 K))
      (f := fun q : Ideal (𝓞 K) => q.ramificationIdx (𝓞 K0) * q.inertiaDeg (𝓞 K0))] at h
  rw [← h]
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (T : Set (HeightOneSpectrum (𝓞 K))) :=
    fun a _ b _ hab => HeightOneSpectrum.ext hab
  calc ∑ v ∈ T, v.asIdeal.ramificationIdx (𝓞 K0) * v.asIdeal.inertiaDeg (𝓞 K0)
      = ∑ q ∈ T.image (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal),
          q.ramificationIdx (𝓞 K0) * q.inertiaDeg (𝓞 K0) :=
        (Finset.sum_image (f := fun q : Ideal (𝓞 K) => q.ramificationIdx (𝓞 K0) * q.inertiaDeg (𝓞 K0)) hinj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset ?_
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      rw [Set.mem_toFinset]
      refine ⟨v.isPrime, ?_⟩
      rw [← hT v hv]
      exact liesOver_under v
end Formalism.MainNotions.Gaps.LocalGlobalPassage

-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.mem_of_mem_localization_restrictScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:04.373511+00:00
-- url     : https://prove2.me/submissions/53520797-a31b-4033-9a5c-ac6f45ecacf5

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_b2.hex_8d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_alg_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (W : Submodule K F) {x : F} (hx : x ∈ localization₂ v.asIdeal (W.restrictScalars R)) : x ∈ W := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs0 := alg_ne_zero (K := K) v hs
  have h1 : algebraMap R K s • x ∈ W := by rw [algebraMap_smul]; exact hsx
  have h2 := W.smul_mem (algebraMap R K s)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hs0, one_smul] at h2
end Formalism.MainNotions.Gaps.LocalGlobalPassage

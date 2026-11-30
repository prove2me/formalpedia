-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.val_of_mem_OOv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:19.150368+00:00
-- url     : https://prove2.me/submissions/8d765ec1-d5ed-4ddd-87b9-c5d0d5770ffc

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_57.hex_be.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_OOv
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
theorem _root_.solution {a : K} (h : a ∈ OOv (K := K) v) : v.valuation K a ≤ 1 := by
  obtain ⟨r, s, hs, rfl⟩ := (mem_OOv v a).mp h
  have h2 : v.valuation K (algebraMap R K s) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact (v.intValuation_eq_one_iff_mem_primeCompl s).2 hs
  rw [map_mul, map_inv₀, h2, inv_one, mul_one]
  exact v.valuation_le_one r
end Formalism.MainNotions.Gaps.LocalGlobalPassage

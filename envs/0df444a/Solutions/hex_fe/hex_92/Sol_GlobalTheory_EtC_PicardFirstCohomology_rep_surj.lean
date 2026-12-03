-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.rep_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:53.873377+00:00
-- url     : https://prove2.me/submissions/9aea0862-5df5-49a1-bfe6-55f05cb210ce

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCocycleCoboundaryIffStatement
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnitsStatement
import Definitions.hex_ae.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocyclesStatement
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatPicMapAlgebraEqOneStatement
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_EtC_PicardFirstCohomology_cd_range
import Theorems.hex_a2.hex_0b.Thm_GlobalTheory_T_exists_etale_faithfullyFlat_picMapAlgebra_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicardFirstCohomology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable (A : Type) [CommRing A]
variable {A} {B : Type} [CommRing B] [Algebra A B]
variable {A : Type} [CommRing A]
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution (c : CommRing.Pic A) : ∃ x, Rep x c := by
  obtain ⟨B, _, _, _, _, hB⟩ := GlobalTheory.T.exists_etale_faithfullyFlat_picMapAlgebra_eq_one A c
  obtain ⟨w, hw, hc⟩ := cd_range c hB
  exact ⟨cg A B (zOf hw), B, inferInstance, inferInstance, inferInstance, inferInstance, w, hw, rfl, hc⟩
end GlobalTheory.EtC.PicardFirstCohomology

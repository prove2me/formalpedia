-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.rep_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:53.2685+00:00
-- url     : https://prove2.me/submissions/6b2c705a-89fd-4b07-af70-781ab5a35e9c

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
import Theorems.hex_7f.hex_80.Thm_GlobalTheory_EtC_PicardFirstCohomology_cg_range
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_T_exists_etaleFaithfullyFlat_refining_etale_surjection
import Theorems.hex_92.hex_3b.Thm_GlobalTheory_T_positiveDegreeClasses_die_on_etaleCover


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
theorem _root_.solution (x : H ℤ (sp A) Gm 1) : ∃ c, Rep x c := by
  obtain ⟨Y, f, hf, hs, hx⟩ := GlobalTheory.T.positiveDegreeClasses_die_on_etaleCover ℤ (Spec (CommRingCat.of A)) Gm 1 one_pos x
  obtain ⟨B, g, h, hg, hh⟩ := GlobalTheory.T.exists_etaleFaithfullyFlat_refining_etale_surjection (CommRingCat.of A) Y f hf hs
  letI : Algebra A B := g.hom.toAlgebra
  haveI : Algebra.Etale A B := hg.1
  haveI : Module.FaithfullyFlat A B := hg.2
  have hx' : pull ℤ (spMap (algebraMap A B)) Gm 1 x = 0 := by
    change pull ℤ (sch.map (Spec.map g)) Gm 1 x = 0
    rw [← hh, Functor.map_comp, pull_comp, hx, map_zero]
  obtain ⟨w, hw, hwx⟩ := cg_range x hx'
  exact ⟨cd A B w, B, inferInstance, inferInstance, inferInstance, inferInstance, w, hw, hwx, rfl⟩
end GlobalTheory.EtC.PicardFirstCohomology

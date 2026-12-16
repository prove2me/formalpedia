-- Prove2me | solution 2 for GlobalTheory.SiegChart.injective_of_flat_local
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:39:00.811686+00:00
-- url     : https://prove2.me/submissions/44ed2ee2-621d-4d35-bffd-6ae45f20d17f

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelPullbackDvrExtensionStatement
import Definitions.hex_5c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompleteUnramifiedResidueLiftStatement
import Definitions.hex_1b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteLocalDomainCoverStatement
import Definitions.hex_39.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparableStatement
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModel
import Definitions.hex_85.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModels
import Definitions.hex_3f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalPrime
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNZOfPolAt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_a4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationLinearAndTorsion
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTotalClosed
import Definitions.hex_5d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegChart
theorem _root_.solution {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (f : A →+* B)
    (hf : f.Flat) (hl : IsLocalHom f) : Function.Injective f := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := hf
  haveI : IsLocalHom (algebraMap A B) := hl
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (⊥ : Ideal A)
  rw [Ideal.map_bot] at h
  have hx' : x ∈ Ideal.comap (algebraMap A B) ⊥ := by
    simp [Ideal.mem_comap, RingHom.algebraMap_toAlgebra, hx]
  rw [h] at hx'
  simpa using hx'

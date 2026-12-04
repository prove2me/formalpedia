-- Prove2me | solution 1 for GlobalTheory.OneBasis.exists_unit_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:22.824502+00:00
-- url     : https://prove2.me/submissions/23cf1bdd-c475-4271-8a63-5362af073fab

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDetStatement
import Definitions.hex_32.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPlaceCentredClosedPointDetectsUnitsStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElementsStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLatticeStatement
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfFormStatement
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocusStatement
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIsoStatement
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedPolarisedFibreAtFieldPointStatement
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaBasisAfterEveryFieldExtensionStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibreStatement
import Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompareStatement
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValuedStatement
import Definitions.hex_32.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtensionStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisRecombinationInvertibleMatrixTraitStatement
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianValueTableMapsUnderBaseChangeStatement
import Definitions.hex_5a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasisStatement
import Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamiliesStatement
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeIffOfFinite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis
namespace GlobalTheory.OneBasis
theorem _root_.solution {V F : Type} [CommRing V] [IsDomain V] [Field F] [Algebra (FractionRing V) F] {r : ℕ}
    {O : ValuationSubring F} (hO : ∀ y, algebraMap (FractionRing V) F y ∈ O ↔ y ∈ Set.range (algebraMap V (FractionRing V)))
    {Φ B : Matrix (Fin r) (Fin r) (FractionRing V)} (hB : (B.map (algebraMap _ F)).det ≠ 0)
    {U : Matrix (Fin r) (Fin r) O} (hU : IsUnit U.det)
    (e : Φ.map (algebraMap _ F) = U.map O.subtype * B.map (algebraMap _ F)) :
    ∃ U₀ : Matrix (Fin r) (Fin r) V, IsUnit U₀.det ∧ Φ = U₀.map (algebraMap V (FractionRing V)) * B := by
  have hB₀ : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun h => hB ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have e₁ : (Φ * B⁻¹).map (algebraMap _ F) = U.map O.subtype := by
    rw [Matrix.map_mul, e, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hB₀,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  choose U₀ hU₀ using fun i j => (hO ((Φ * B⁻¹) i j)).1 (by
    rw [show algebraMap _ F ((Φ * B⁻¹) i j) = (U i j : F) from congrFun (congrFun e₁ i) j]; exact (U i j).2)
  have e₂ : (Matrix.of U₀).map (algebraMap V (FractionRing V)) = Φ * B⁻¹ := Matrix.ext hU₀
  refine ⟨Matrix.of U₀, ?_, by rw [e₂, Matrix.nonsing_inv_mul_cancel_right _ _ hB₀]⟩
  have e₃ : algebraMap _ F (algebraMap V (FractionRing V) (Matrix.of U₀).det) = (U.det : F) := by
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e₂, e₁]
    exact (RingHom.map_det O.subtype U).symm
  obtain ⟨a, ha⟩ := hU.exists_right_inv
  have ha' : (U.det : F) * a = 1 := congrArg Subtype.val ha
  obtain ⟨z, hz⟩ := (hO (algebraMap V (FractionRing V) (Matrix.of U₀).det)⁻¹).1 (by
    rw [map_inv₀, e₃, ← eq_inv_of_mul_eq_one_right ha']; exact a.2)
  refine IsUnit.of_mul_eq_one z (IsFractionRing.injective V (FractionRing V) ?_)
  rw [map_mul, hz, map_one, mul_inv_cancel₀]
  intro h0
  rw [h0, map_zero] at e₃
  rw [← e₃, zero_mul] at ha'
  exact zero_ne_one ha'
end GlobalTheory.OneBasis

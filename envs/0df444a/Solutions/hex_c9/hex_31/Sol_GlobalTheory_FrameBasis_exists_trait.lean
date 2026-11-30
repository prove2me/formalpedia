-- Prove2me | solution 1 for GlobalTheory.FrameBasis.exists_trait
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:20:38.002908+00:00
-- url     : https://prove2.me/submissions/3bb205b6-51cf-4e2f-ab36-75f531692873

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_9c.hex_3f.Thm_GlobalTheory_FrameBasis_exists_trait_ring
import Theorems.hex_72.hex_42.Thm_GlobalTheory_GenericExt_flat_fromSpecStalk
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
namespace GlobalTheory.FrameBasis
theorem _root_.solution {Z : Scheme.{0}} [IsLocallyNoetherian Z] (z : Z ⟶ Sp ℤ) [Flat z] (hZ : Geo.Tor.IsNormalScheme Z) (p : Z) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (χ : Sp W ⟶ Z),
      CDvr W ∧ χ (IsLocalRing.closedPoint W) = p := by
  have := (hZ p).1
  have := GlobalTheory.GenericExt.flat_fromSpecStalk Z p
  have : CharZero (Z.presheaf.stalk p) := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.fromSpecStalk p ≫ z)
    have hf : Flat (Spec.map φ) := by rw [hφ]; infer_instance
    have hf' : φ.hom.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hf
    have hf'' : Module.Flat ℤ (Z.presheaf.stalk p) := by
      rw [← RingHom.flat_algebraMap_iff]
      convert hf' using 1
      exact Subsingleton.elim _ _
    exact charZero_of_injective_algebraMap (R := ℤ) (FaithfulSMul.algebraMap_injective ℤ _)
  obtain ⟨W, _, _, _, φ, hW, _⟩ := exists_trait_ring (Z.presheaf.stalk p)
  refine ⟨W, inferInstance, inferInstance, inferInstance, spMap φ ≫ Z.fromSpecStalk p, hW, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans
    (Eq.trans (congrArg (Z.fromSpecStalk p) (IsLocalRing.comap_closedPoint φ)) (Scheme.fromSpecStalk_closedPoint (x := p)))
end GlobalTheory.FrameBasis

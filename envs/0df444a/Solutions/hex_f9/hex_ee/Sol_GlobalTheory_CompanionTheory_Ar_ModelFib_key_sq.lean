-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ModelFib.key_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:39:31.309727+00:00
-- url     : https://prove2.me/submissions/74199e5e-8155-437f-b9b2-815c270c1f31

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteDvrDominatingValuationStatement
import Definitions.hex_b6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricPowerFreeFunctorialStatement
import Definitions.hex_83.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFreeStatement
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_91.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFree
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ModelFib
open IsLocalRing
namespace GlobalTheory.CompanionTheory.Ar.ModelFib
theorem _root_.solution (X : Scheme.{0}) (z : X) (k R : Type) [Field k] [Algebra (X.residueField z) k] [CommRing R]
    [IsLocalRing R] (g : X.presheaf.stalk z →+* R) [IsLocalHom g] (s : k →+* ResidueField R)
    (hs : s.comp (algebraMap (X.residueField z) k) = ResidueField.map g) :
    spMap s ≫ Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) k)) ≫ X.fromSpecResidueField z =
      spMap (residue R) ≫ spMap g ≫ X.fromSpecStalk z := by
  have e : (s.comp (algebraMap (X.residueField z) k)).comp
      (residue (X.presheaf.stalk z)) = (residue R).comp g := by
    rw [hs]; rfl
  have a₁ : spMap s ≫ Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) k)) ≫
      spMap (residue (X.presheaf.stalk z)) = spMap (residue R) ≫ spMap g := by
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) e
  show _ ≫ _ ≫ (spMap (residue (X.presheaf.stalk z)) ≫ X.fromSpecStalk z) = _
  rw [← Category.assoc (spMap (residue R)), ← a₁]
  simp only [Category.assoc]
  rfl
end GlobalTheory.CompanionTheory.Ar.ModelFib

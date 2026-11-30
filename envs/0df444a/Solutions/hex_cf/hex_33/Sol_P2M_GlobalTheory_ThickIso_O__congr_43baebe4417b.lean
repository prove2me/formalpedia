-- Prove2me | solution 1 for P2M_GlobalTheory_ThickIso_O__congr_43baebe4417b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:49:23.569941+00:00
-- url     : https://prove2.me/submissions/444fafd9-ee52-4d27-bbae-5587794569e8

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
namespace GlobalTheory.ThickIso
theorem _root_.solution {T T' : Over (Spec (CommRingCat.of R))} (b : T ⟶ D.P.A) (b' : T' ⟶ D.P.A) {W : Scheme.{0}}
    (π : W ⟶ T.left) (x : W ⟶ T'.left) (h : π ≫ b.left = x ≫ b'.left) (χ : D.X) (k : Fin 4) :
    π ≫ D.Oφ b χ k = x ≫ D.Oφ b' χ k := by
  have hT : π ≫ T.hom = x ≫ T'.hom := by
    rw [← Over.w b, ← Over.w b', ← Category.assoc, h, Category.assoc]
  let p : Over.mk (π ≫ T.hom) ⟶ T := Over.homMk π
  let q : Over.mk (π ≫ T.hom) ⟶ T' := Over.homMk x hT.symm
  have hb : p ≫ b = q ≫ b' := by
    ext
    exact h
  have hu : p ≫ toUnit T = q ≫ toUnit T' := toUnit_unique _ _
  have key : ∀ (f : T ⟶ D.P.A) (f' : T' ⟶ D.P.A), p ≫ f = q ≫ f' → π ≫ f.left = x ≫ f'.left :=
    fun f f' e => congrArg Over.Hom.left e
  have e1 : p ≫ (toUnit T ≫ D.c χ) = q ≫ (toUnit T' ≫ D.c χ) := by
    rw [← Category.assoc, hu, Category.assoc]
  simp only [DegPre.Oφ, padd]
  match k with
  | 0 => exact key _ _ (by rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hb, e1])
  | 1 => exact key _ _ e1
  | 2 => exact key _ _ hb
  | 3 => exact key _ _ (by rw [← Category.assoc, ← Category.assoc, hu])
end GlobalTheory.ThickIso

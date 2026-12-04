-- Prove2me | solution 1 for GlobalTheory.SelfUnif.wv_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:24.245479+00:00
-- url     : https://prove2.me/submissions/73a697cc-9e5c-425a-87b9-836ab95feea4

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
  (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.toPre.P.A ≅ A.A)
  (hA : IsMonHom eA.hom)
  (hw : ∃ w : LB.Iso (A.L.pull eA.hom.left) (D.toPre.P.L.pull (pullback.fst D.toPre.P.A.hom (jK R))), w.IsGen)
namespace GlobalTheory.SelfUnif
theorem _root_.solution (e k : ℕ) (σ : H0 D.toPre.P.L k) (y : (thickObj R I e D.toPre.P.A).left) {J}
    (hJ : Good D.toPre.P.L y J) (jL : D.toPre.P.L.ι) (hL : DVR.fGl I D.toPre.P.A e y ∈ D.toPre.P.L.U jL) :
    (DVR.wv (selfPre D A eA hA hw) e (𝟙 _) y (J (DVR.fGl I D.toPre.P.A e)) jL ^ k).val *
      DVR.sv (selfPre D A eA hA hw) k σ (DVR.fGl I D.toPre.P.A e) y jL = sval σ (DVR.fGl I D.toPre.P.A e) y J := by
  have a := selfW_ident I D.toPre e _ (𝟙 _) y _ _ (hJ (DVR.fGl I D.toPre.P.A e)) hL
  have b := sec_trans σ (DVR.fGl I D.toPre.P.A e) y (j := fun _ => J (DVR.fGl I D.toPre.P.A e)) (j' := fun _ => jL)
    (Set.mem_iInter.2 fun _ => hJ (DVR.fGl I D.toPre.P.A e)) (Set.mem_iInter.2 fun _ => hL)
  rw [trF, Fintype.prod_unique, zpow_natCast] at b
  exact (congrArg (fun u : ((thickObj R I e D.toPre.P.A).left.presheaf.stalk y)ˣ => (u ^ k).val *
    DVR.sv (selfPre D A eA hA hw) k σ (DVR.fGl I D.toPre.P.A e) y jL) a).trans b.symm
end GlobalTheory.SelfUnif

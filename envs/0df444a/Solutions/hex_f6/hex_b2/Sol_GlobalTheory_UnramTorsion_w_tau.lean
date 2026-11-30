-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.w_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:34.495236+00:00
-- url     : https://prove2.me/submissions/d67fc804-ac1d-4cc5-8715-47a113ff7fa3

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable {T : Over (Spec (CommRingCat.of R))} (ρ : TF (R := R) F ⟶ T) {z : (TF (R := R) F).left}
  {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J) {U : Type} [CommGroup U]
  (w : ((TF (R := R) F).left.presheaf.stalk z)ˣ →* U)
  (hw : ∀ (Y : Scheme.{0}) (K : Type) [Fintype K] (φ : K → (Y ⟶ D.P.A.left)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb D.P.L φ ε)) (r : T.left ⟶ Y), w (val t (ρ.left ≫ r) z J) = 1)
include hJ hw
namespace GlobalTheory.UnramTorsion
theorem _root_.solution (a b : D.X) : w (tauVal D F a b z J) =
    w (val (D.psi (a + b)) ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) z J) *
      (w (val (D.psi a) ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) z J))⁻¹ *
      (w (val (D.psi b) ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) z J))⁻¹ := by
  have e : tauVal D F a b z J = _ :=
    (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) rfl (val_inv _ _))) (val_inv _ _))) ((val_inv _ _).trans (congrArg (·⁻¹) (val_pull hJ _ _ _))))
  have h : ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) ≫ (toUnit (TK R)).left = ρ.left ≫ T.hom :=
    (congrArg (· ≫ jK R) (Category.id_comp _)).trans (Over.w ρ).symm
  have r := hw _ _ _ _ D.rig T.hom
  rw [← h] at r
  rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv]
  exact (congrArg (_ * ·⁻¹) r).trans (by rw [inv_one, _root_.mul_one])
end GlobalTheory.UnramTorsion

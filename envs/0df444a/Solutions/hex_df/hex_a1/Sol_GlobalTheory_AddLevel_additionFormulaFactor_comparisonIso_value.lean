-- Prove2me | solution 1 for GlobalTheory.AddLevel.additionFormulaFactor_comparisonIso_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:54.961618+00:00
-- url     : https://prove2.me/submissions/d65f5179-0d6b-455a-9536-c30fa8758db8

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Theorems.hex_f1.hex_c3.Thm_GlobalTheory_addition_factor_through_cubical_even_iso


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
open GlobalTheory.UU
open GlobalTheory GlobalTheory.AddLevel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {e : ℕ}
namespace GlobalTheory.AddLevel
theorem _root_.solution (U : PreU I D A G) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {z : T.left} {JG} {J}
    (hG : Good U.P.L.L z JG) (hJ : Good D.P.L z J) (W : (T ⟶ thickObj R I e G) → (T.left.presheaf.stalk z)ˣ)
    (hW : ∀ x, W x = gw (U.w e) x.left z (J (x.left ≫ (U.gt e).pG.left)) (fun _ => JG (x.left ≫ (fstG I e G).left)))
    (x y : T ⟶ thickObj R I e G) :
    W x ^ 2 * W y ^ 2 * @id (T.left.presheaf.stalk z)ˣ
        (kap0 U.P.c U.P.sym (T := (Over.map (thick R I e)).obj T) z JG (toG G T x) (toG G T y)) =
      @id (T.left.presheaf.stalk z)ˣ
        (kap0 D.cub D.sym (T := (Over.map (thick R I e)).obj T) z J (toB (U.gt e) T x) (toB (U.gt e) T y)) *
        (W (x * y) * W (x * y⁻¹)) := by
  obtain ⟨h₁, h₂, h₃⟩ := U.w_vals e T z JG J hG hJ W hW
  have h := GlobalTheory.addition_factor_through_cubical_even_iso _ _ W _ _
    (fun a b c => cubV U.P.c (T := (Over.map (thick R I e)).obj T) z JG (toG G T a) (toG G T b) (toG G T c))
    (fun a b c => cubV D.cub (T := (Over.map (thick R I e)).obj T) z J (toB (U.gt e) T a) (toB (U.gt e) T b)
      (toB (U.gt e) T c)) _ _ h₁ h₂ h₃ x y
  simp only [map_inv] at h
  exact h
end GlobalTheory.AddLevel

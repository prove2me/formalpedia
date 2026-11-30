-- Prove2me | solution 1 for GlobalTheory.AddLevel.torusCoordinate_sum_difference_additionFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:17.941023+00:00
-- url     : https://prove2.me/submissions/de8303bd-9bd3-405d-9d79-a5d39c332260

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
import Theorems.hex_c4.hex_30.Thm_GlobalTheory_AddLevel_unit_alg
import Theorems.hex_5c.hex_13.Thm_GlobalTheory_AddLevel_val_t_add
import Theorems.hex_4f.hex_9d.Thm_GlobalTheory_UU_torus_coord_add
import Theorems.hex_02.hex_8d.Thm_GlobalTheory_cub_coord_mul_mul_inv
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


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
theorem _root_.solution (hGF : GlobalFnsSt) (g : GtCoord I D e G) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    {z : T.left} {J} (hJ : Good D.P.L z J) (x y : T ⟶ thickObj R I e G) (a b : D.X) :
    @id (T.left.presheaf.stalk z)ˣ
        (kap0 D.cub D.sym (T := (Over.map (thick R I e)).obj T) z J (toB g T x) (toB g T y)) *
        (val (g.t a) (x * y).left z J * val (g.t b) (x * y⁻¹).left z J) =
      @id (T.left.presheaf.stalk z)ˣ (kapV D a b (T := (Over.map (thick R I e)).obj T) z J (toB g T x) (toB g T y)) *
        (val (g.t (a + b)) x.left z J * val (g.t (a - b)) y.left z J) :=
  unit_alg (GlobalTheory.cub_coord_mul_mul_inv _ (T.left.presheaf.stalk z)ˣ D.X
    (cubV D.cub (T := (Over.map (thick R I e)).obj T) z J)
    (isCub_cubV D.cub (T := (Over.map (thick R I e)).obj T) hJ) _ (toB g T) (cT D _)
    (fun a b => (congrArg (toUnit _ ≫ ·) (D.c_add a b)).trans (MonObj.comp_mul _ _ _))
    (fun a x => val (g.t a) x.left z J) (val_t_add g hJ)
    (fun a x y => torus_coord_add hGF R I D e G g T x y a z J hJ) a b x y)
end GlobalTheory.AddLevel

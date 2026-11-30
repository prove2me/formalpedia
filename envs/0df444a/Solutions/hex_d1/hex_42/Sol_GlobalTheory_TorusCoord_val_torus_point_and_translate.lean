-- Prove2me | solution 1 for GlobalTheory.TorusCoord.val_torus_point_and_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:42:31.69464+00:00
-- url     : https://prove2.me/submissions/d479d625-8a0d-4061-b32b-1fcd9e99ecd2

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_TorusCoord_val_congr
import Theorems.hex_f4.hex_da.Thm_GlobalTheory_TorusCoord_val_torus
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_TorusCoord_val_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
namespace GlobalTheory.TorusCoord
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (e : ℕ) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (τ : Z ⟶ splitTorus _ D.X) (y : Z ⟶ thickObj R I e G) (z : Z.left) (J : (Z.left ⟶ D.P.A.left) → D.P.L.ι), Geo.Tor.Good D.P.L z J → ∀ χ : D.X, Geo.Tor.val (g.t χ) (τ ≫ g.i).left z J = Geo.Tor.gm τ.left z ⊤ (charUnit _ D.X χ) ∧ Geo.Tor.val (g.t χ) ((τ ≫ g.i) * y).left z J = Geo.Tor.gm τ.left z ⊤ (charUnit _ D.X χ) * Geo.Tor.val (g.t χ) y.left z J := by
  intro R _ _ I D e G _ _ g Z τ y z J hJ χ
  refine ⟨?_, GlobalTheory.TorusCoord.val_torus g χ hJ τ y⟩
  rw [GlobalTheory.TorusCoord.val_congr g χ (_root_.mul_one (τ ≫ g.i)).symm z J, GlobalTheory.TorusCoord.val_torus g χ hJ τ 1,
    GlobalTheory.TorusCoord.val_unit g χ hJ, _root_.mul_one]
end GlobalTheory.TorusCoord

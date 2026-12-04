-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.isIso_fullObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:49.549543+00:00
-- url     : https://prove2.me/submissions/3b8f432a-072c-4f9d-b36b-d5eb23767dcf

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_d7.hex_18.Thm_GlobalTheory_Models_RankZeroFamily_isIso_of_no_two_torsion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.RankZeroFamily
open RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {n N : ℕ}
namespace GlobalTheory.Models.RankZeroFamily
theorem _root_.solution (hD : D.p + D.q = 0) {S : Scheme.{0}} [IsReduced S] {s : S ⟶ Sp (RZ H n N)} [Flat s]
    {t : SAB H S} {lv : D.La → (𝟙_ (Over S) ⟶ t.G)} (o : FullObj D s t lv) : IsIso t.G.hom := by
  refine isIso_of_no_two_torsion s _ ⟨t.semi.comm, t.semi.smooth, o.proper, t.semi.geomConnected⟩
    fun k _ _ _ x g hg => ?_
  obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
  obtain ⟨-, I, -⟩ := o.geom k x β hβ
  have := subsingleton_La hD
  obtain ⟨a, rfl⟩ := (I.onto 2 two_pos g).1 hg
  exact (I.ker 2 two_pos a).2 ⟨0, Subsingleton.elim _ _⟩
end GlobalTheory.Models.RankZeroFamily

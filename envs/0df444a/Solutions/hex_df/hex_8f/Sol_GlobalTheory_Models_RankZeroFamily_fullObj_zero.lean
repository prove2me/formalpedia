-- Prove2me | solution 1 for GlobalTheory.Models.RankZeroFamily.fullObj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:41.993188+00:00
-- url     : https://prove2.me/submissions/c13eec6d-ae9c-421e-a7db-81e4067e07b6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_62.hex_60.Thm_GlobalTheory_HostModel_exists_roots
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_Models_FamTest_exists_roots
import Theorems.hex_26.hex_f9.Thm_GlobalTheory_Models_FamTest_weilIs_zero
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Models_Inhab_isProper_zeroTriple
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (hD : D.p + D.q = 0) {S : Scheme.{0}} (s : S ⟶ Sp (RZ H n N)) :
    FullObj D s (Inhab.zeroTriple H S) (fun _ => 1) := by
  have hz := isIso_zeroTriple (H := H) S
  have := subsingleton_La hD
  refine ⟨Inhab.isProper_zeroTriple S, (Out.Inh.zeroPolAV S).ample, fun _ _ _ _ _ => hom_unique hz _ _,
    fun _ _ => (_root_.mul_one _).symm, fun _ => rfl, fun k _ _ _ x β _ => ?_⟩
  obtain ⟨ζ, h₁, h₂, h₃⟩ := FamTest.exists_roots β
  refine ⟨fun τ => ⟨fun _ => lieMult_zero hz _ _ _ (by omega), fun _ => lieMult_zero hz _ _ _ (by omega)⟩,
    ⟨ζ, h₁, h₂, fun _ _ => 1, fun _ _ _ => hom_unique hz _ _, fun _ _ _ => hom_unique hz _ _,
      fun _ _ _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩,
      fun _ _ _ => ⟨fun _ => ⟨0, hom_unique hz _ _⟩, fun _ => hom_unique hz _ _⟩,
      fun _ _ _ _ _ => hom_unique hz _ _, fun m _ a b => ?_⟩, h₃, fun _ => hom_unique hz _ _⟩
  have e : unitOn (ζ m ^ D.EF a b) = 1 := by
    rw [Subsingleton.elim b 0, map_zero, zpow_zero, unitOn, map_one]
  rw [e]
  exact weilIs_zero hz (Inhab.zeroTriple H S).PP.isLB (triv_rig hz _) _ _ _
end GlobalTheory.Models.RankZeroFamily

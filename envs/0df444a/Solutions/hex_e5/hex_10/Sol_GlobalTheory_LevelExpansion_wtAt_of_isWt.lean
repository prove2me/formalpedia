-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.wtAt_of_isWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:09:23.458918+00:00
-- url     : https://prove2.me/submissions/9b5b7434-334e-4feb-a9d1-4d8256b0e5d3

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_LevelExpansion_act_mem
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LiftTest_gs_comp
import Theorems.hex_6b.hex_53.Thm_GlobalTheory_LiftTest_stalkMap_injective_of_flat
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_LinDescent_gs_appLE
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_LinDescent_gs_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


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
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
namespace GlobalTheory.LevelExpansion
theorem _root_.solution [IsMonHom q] (hi : IsPullback i (toUnit _) q η[B]) {V : B.left.Opens}
    {a : Γ(G.left, q.left ⁻¹ᵁ V)} {χ : X} (h : IsWt i (q.left ⁻¹ᵁ V) a χ) : WtAt i (q.left ⁻¹ᵁ V) a χ := by
  intro Z t y z hz
  let W : Z.left.Opens := y.left ⁻¹ᵁ (q.left ⁻¹ᵁ V)
  let Z' : Over S := Over.mk (W.ι ≫ Z.hom)
  let κ : Z' ⟶ Z := Over.homMk W.ι rfl
  let z' : Z'.left := (⟨z, hz⟩ : W.toScheme)
  have h₂ : ⊤ ≤ (κ ≫ y).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) := fun w _ => (show W.toScheme from w).2
  have h₁ : ⊤ ≤ (((κ ≫ t) ≫ i) * (κ ≫ y)).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) := fun w _ => act_mem hi _ _ w (h₂ trivial)
  have E := congrArg (gs (𝟙 Z'.left) z' ⊤) (h Z' (κ ≫ t) (κ ≫ y) h₁ h₂)
  rw [gs_mul _ z' ⊤ trivial, gs_appLE _ _ ⊤ _ _ z' trivial, gs_appLE _ _ ⊤ _ _ z' trivial] at E
  have e₁ : gs (𝟙 Z'.left) z' ⊤ ((κ ≫ t).left.appTop.hom (charUnit S X χ).val) =
      gs (𝟙 Z'.left ≫ (κ ≫ t).left) z' ⊤ (charUnit S X χ).val := gs_pull (𝟙 Z'.left) (κ ≫ t).left z' ⊤ trivial _
  have e₂ : ((κ ≫ t) ≫ i) * (κ ≫ y) = κ ≫ ((t ≫ i) * y) := by rw [MonObj.comp_mul, Category.assoc]
  rw [e₁, e₂, Category.id_comp, Category.id_comp, Category.id_comp, Over.comp_left, Over.comp_left,
    Over.comp_left] at E
  have : Flat κ.left := inferInstanceAs (Flat W.ι)
  apply LiftTest.stalkMap_injective_of_flat κ.left z'
  exact ((LiftTest.gs_comp κ.left _ z' _ (act_mem hi t y z hz) a).symm.trans E).trans
    ((congrArg₂ (· * ·) (LiftTest.gs_comp κ.left _ z' ⊤ trivial _) (LiftTest.gs_comp κ.left _ z' _ hz a)).trans
      (map_mul _ _ _).symm)
end GlobalTheory.LevelExpansion

-- Prove2me | solution 1 for GlobalTheory.GrpAlg.exists_group_operations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:21.498543+00:00
-- url     : https://prove2.me/submissions/264856ec-7ed9-4bc2-8caa-df6ad82765c5

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAlgebraizationGroupOperationsCdvr
import Theorems.hex_fe.hex_c3.Thm_GlobalTheory_GrpAlg_exists_group_operations_of_extend
import Theorems.hex_22.hex_f4.Thm_GlobalTheory_GrpAlg_isPullback_fstG
import Theorems.hex_d6.hex_a9.Thm_GlobalTheory_GrpAlg_thickMap_hom
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_GrpAlg_thickMap_proj
import Theorems.hex_0b.hex_4e.Thm_GlobalTheory_AbLaw_isProjBy_tensor
import Theorems.hex_34.hex_c1.Thm_GlobalTheory_MorAlg_exists_hom_of_thickenings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GrpAlg
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1))))) [∀ e, GrpObj (Y e)] (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsGrpPullback (Y e) (Y (e + 1)) (thickTrans V _ e) (β e)) → ∀ (B : Over (Spec (CommRingCat.of V))) (b : ∀ e, (Y e).left ⟶ B.left), IsProjBy B.hom → Flat B.hom → (∀ e, IsPullback (b e) (Y e).hom B.hom (thick V (IsLocalRing.maximalIdeal V) e)) → (∀ e, β e ≫ b (e + 1) = b e) → ∃ (mu : B ⊗ B ⟶ B) (io : B ⟶ B) (un : 𝟙_ _ ⟶ B), (∀ e (T : Over (Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1))))) (x y : T ⟶ Y e) (x₀ y₀ : Over.mk (T.hom ≫ thick V (IsLocalRing.maximalIdeal V) e) ⟶ B), x₀.left = x.left ≫ b e → y₀.left = y.left ≫ b e → (lift x₀ y₀ ≫ mu).left = (x * y).left ≫ b e ∧ (x₀ ≫ io).left = (x⁻¹).left ≫ b e ∧ (toUnit (Over.mk (T.hom ≫ thick V (IsLocalRing.maximalIdeal V) e)) ≫ un).left = (1 : T ⟶ Y e).left ≫ b e) := by
  intro V _ _ _ _ Y _ β hβ B b hB hfl hb hβb
  have hfl₂ : Flat (B ⊗ B).hom := by
    change Flat (pullback.fst B.hom B.hom ≫ B.hom)
    infer_instance
  exact GlobalTheory.GrpAlg.exists_group_operations_of_extend (S := Spec (CommRingCat.of V))
    (R := fun e => Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1))))
    (thick V (IsLocalRing.maximalIdeal V)) (thickTrans V (IsLocalRing.maximalIdeal V)) Y β hβ B b hb hβb
    (fun W e => thickObj V (IsLocalRing.maximalIdeal V) e W)
    (fun W e => (fstG (IsLocalRing.maximalIdeal V) e W).left)
    (fun W e => GlobalTheory.GrpAlg.isPullback_fstG _ e W) (fun W e => thickMap V (IsLocalRing.maximalIdeal V) e W)
    (fun W e => GlobalTheory.GrpAlg.thickMap_hom _ e W) (fun W e => GlobalTheory.GrpAlg.thickMap_proj _ e W)
    (fun W => IsProjBy W.hom ∧ Flat W.hom) (fun W hW => GlobalTheory.MorAlg.exists_hom_of_thickenings V W B hW.1 hB hW.2)
    ⟨isProjBy_tensor V B B hB hB, hfl₂⟩ ⟨hB, hfl⟩
    ⟨isProjBy_id V, inferInstanceAs (Flat (𝟙 (Spec (CommRingCat.of V))))⟩
end GlobalTheory.GrpAlg

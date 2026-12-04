-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_carried_forth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:54.757172+00:00
-- url     : https://prove2.me/submissions/44f19983-0ae9-40e6-8d62-888dc959a27b

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_32.hex_e3.Thm_GlobalTheory_FrameMove_exists_carry
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
variable {F : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {pm : Y' ⟶ Y}
namespace GlobalTheory.FrameMove
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} (hw : PGen w) [hi : IsIso pm]
    (h : pm ≫ p = p' ≫ F) (t : LB.Sec (pullOne L' p')) : ∃ σ : LB.Sec (pullOne L p), Carried w pm t σ := by
  obtain ⟨q, q₁, q₂⟩ := hi.out
  have h' : p = (q ≫ p') ≫ F := by rw [Category.assoc, ← h, ← Category.assoc, q₂, Category.id_comp]
  have e : ∀ y, p y = F (p' (q y)) := fun y => congrArg (fun g => g y) h'
  have le : ∀ j i, p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i ≤ (q ≫ p') ⁻¹ᵁ ((L.pull F).U (fun _ => j) ⊓ L'.U i) :=
    fun j i y hy => ⟨mem_pull.2 (show F (p' (q y)) ∈ _ from e y ▸ hy.1), hy.2⟩
  have k : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j i, p (r z) ∈ L.U j → p' (q (r z)) ∈ L'.U i →
      gm r z _ (res (le j i) (pullU (q ≫ p') _ (w.s (fun _ => j, i)))) = gw w (r ≫ q ≫ p') z j i :=
    fun Z r z j i hj hi => by
      have m : r z ∈ p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i := ⟨hj, hi⟩
      exact (gm_res r z (le j i) m _).trans (gm_pull r (q ≫ p') z _ (le j i m) _)
  obtain ⟨σ, hσ⟩ := exists_carry hL hL' p p' q
    (fun j i => res (le j i) (pullU (q ≫ p') _ (w.s (fun _ => j, i))))
    (fun y j j' i i' hj hj' hi hi' => by
      rw [k _ _ y j i hj hi, k _ _ y j' i' hj' hi', Category.id_comp,
        hw _ (q ≫ p') y j j' i i' (show F (p' (q y)) ∈ _ from e y ▸ hj)
          (show F (p' (q y)) ∈ _ from e y ▸ hj') hi hi', ← h']) t
  refine ⟨σ, fun Z r z j i hj hi => ?_⟩
  have e₁ : q (pm (r z)) = r z := congrArg (fun g => g (r z)) q₁
  have hj' : p ((r ≫ pm) z) ∈ L.U j := by
    show p (pm (r z)) ∈ _
    rw [e, e₁]; exact hj
  have hi' : p' (q ((r ≫ pm) z)) ∈ L'.U i := by
    show p' (q (pm (r z))) ∈ _
    rw [e₁]; exact hi
  have e₂ : (r ≫ pm) ≫ q = r := by rw [Category.assoc, q₁, Category.comp_id]
  rw [hσ Z (r ≫ pm) z j i hj' hi', k Z (r ≫ pm) z j i hj' hi', ← Category.assoc, e₂]
end GlobalTheory.FrameMove

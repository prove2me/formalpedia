-- Prove2me | solution 1 for GlobalTheory.FrameLift.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:06:11.590301+00:00
-- url     : https://prove2.me/submissions/6436dd2f-5da3-44e7-ab85-d3d2eb12db0c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
namespace GlobalTheory.FrameLift
theorem _root_.solution (hL : L.IsLB) (hL₂ : L₂.IsLB) {w : LB.Iso L₂ (L.pull φ)} (hw : w.IsGen) {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A}
    {p : Y₂ ⟶ Y} (hp : p ≫ q = q₂ ≫ φ) {n : Y ⟶ Y₂} (hn : n ≫ p = 𝟙 _) (hn' : p ≫ n = 𝟙 _)
    (s₂ : LB.Sec (LOne L₂ q₂)) : ∃ s : LB.Sec (LOne L q), Rel w p s₂ s := by
  have hq : (n ≫ q₂) ≫ φ = q := by rw [Category.assoc, ← hp, ← Category.assoc, hn, Category.id_comp]
  have e : ∀ y, φ (q₂ (n y)) = q y := fun y => pt_eq hq y
  have le : ∀ j i, ch L q i ⊓ n ⁻¹ᵁ ch L₂ q₂ j ≤ (n ≫ q₂) ⁻¹ᵁ ((L.pull φ).U (fun _ => i) ⊓ L₂.U j) := fun j i y hy =>
    ⟨mem_pull.2 ((congrArg (· ∈ L.U i) (e y)).mpr (mem_ch.1 hy.1)), (mem_ch (y := n y)).1 hy.2⟩
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j i, q₂ (n (r z)) ∈ L₂.U j → q (r z) ∈ L.U i →
      gm r z _ (res (le j i) (pullU (n ≫ q₂) _ (w.s (fun _ => i, j)))) = gw w (r ≫ n ≫ q₂) z i j :=
    fun Z r z j i hj hi =>
    have hz : r z ∈ ch L q i ⊓ n ⁻¹ᵁ ch L₂ q₂ j := ⟨mem_ch.2 hi, mem_ch.2 hj⟩
    (gm_res r z _ hz _).trans (gm_pull r (n ≫ q₂) z _ (le j i hz) _)
  obtain ⟨s, hs⟩ := exists_move hL₂ hL n (fun j i => res (le j i) (pullU (n ≫ q₂) _ (w.s (fun _ => i, j))))
    (fun y j j' i i' hj hj' hi hi' => by
      rw [v _ _ y j i hj hi, v _ _ y j' i' hj' hi', Category.id_comp,
        (isGen_iff w).1 hw _ (n ≫ q₂) y i i' j j' ((congrArg (· ∈ L.U i) (e y)).mpr hi)
          ((congrArg (· ∈ L.U i') (e y)).mpr hi') hj hj', hq, mul_right_comm, inv_mul_cancel_right]) s₂
  refine ⟨s, fun Z r z i j hi hj => ?_⟩
  have e₁ : (r ≫ p) ≫ n = r := by rw [Category.assoc, hn', Category.comp_id]
  have hi' : q ((r ≫ p) z) ∈ L.U i := (congrArg (· ∈ L.U i) (pt_eq hp (r z))).mpr hi
  have hj' : q₂ (n ((r ≫ p) z)) ∈ L₂.U j := (congrArg (fun t => q₂ t ∈ L₂.U j) (pt_eq e₁ z)).mpr hj
  rw [hs Z (r ≫ p) z j i hj' hi', v Z (r ≫ p) z j i hj' hi', ← Category.assoc, e₁]
end GlobalTheory.FrameLift

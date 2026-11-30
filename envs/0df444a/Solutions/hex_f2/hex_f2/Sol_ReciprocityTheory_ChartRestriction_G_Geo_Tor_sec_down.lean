-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:22.923902+00:00
-- url     : https://prove2.me/submissions/37125fca-26c7-4c71-9de6-aa2db9040563

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (σ : ∀ j, Γ(X', F ⁻¹ᵁ L.U j))
    (hσ : ∀ (y : X') j j', F y ∈ L.U j → F y ∈ L.U j' →
      gs (𝟙 X') y _ (σ j) = (gm F y (L.U j ⊓ L.U j') (L.g j j')).val * gs (𝟙 X') y _ (σ j')) :
    ∃ s : LB.Sec L', ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j k, F (r z) ∈ L.U j → r z ∈ L'.U k →
      gs r z _ (σ j) = (gw w r z j k).val * gs r z _ (s.f k) := by
  have le : ∀ j k, L'.U k ⊓ F ⁻¹ᵁ L.U j ≤ (L.pull F).U (fun _ => j) ⊓ L'.U k := fun j k y hy => ⟨mem_pull.2 hy.2, hy.1⟩
  have tr : ∀ (y : X') j j' k k', F y ∈ L.U j → F y ∈ L.U j' → y ∈ L'.U k → y ∈ L'.U k' → gw w (𝟙 X') y j k =
      gm F y _ (L.g j j') * (gm (𝟙 X') y _ (L'.g k k'))⁻¹ * gw w (𝟙 X') y j' k' := fun y j j' k k' a b c d => by
    have := hw _ (𝟙 X') y j j' k k' a b c d
    rwa [Category.id_comp] at this
  have glue : ∀ k, ∃ a : Γ(X', L'.U k), ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j, F (r z) ∈ L.U j → r z ∈ L'.U k →
      gs r z _ a = ((gw w r z j k)⁻¹).val * gs r z _ (σ j) := by
    intro k
    obtain ⟨u, hu⟩ : ∃ u : ∀ j, Γ(X', L'.U k ⊓ F ⁻¹ᵁ L.U j), ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j,
        r z ∈ L'.U k ⊓ F ⁻¹ᵁ L.U j → gs r z _ (u j) = ((gw w r z j k)⁻¹).val * gs r z _ (σ j) :=
      ⟨fun j => ((res (le j k) (w.s (fun _ => j, k)))⁻¹).val * resG X' inf_le_right (σ j), fun Z r z j hz =>
        (gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ hz _).trans (congrArg Units.val
          ((map_inv _ _).trans (congrArg (·⁻¹) (gm_res r z (le j k) hz _))))) (gs_res r z _ hz _))⟩
    obtain ⟨a, ha, -⟩ := X'.sheaf.existsUnique_gluing' (fun j => L'.U k ⊓ F ⁻¹ᵁ L.U j) (L'.U k)
      (fun j => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨j, hj⟩ := exists_chart hL (F y)
        exact Opens.mem_iSup.2 ⟨j, hy, hj⟩) u
      (fun j j' => fn_ext (V := (L'.U k ⊓ F ⁻¹ᵁ L.U j) ⊓ (L'.U k ⊓ F ⁻¹ᵁ L.U j')) fun y hy => by
        refine (gs_res (𝟙 X') y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 X') y inf_le_right hy _).symm)
        rw [hu _ _ y j hy.1, hu _ _ y j' hy.2, hσ y j j' hy.1.2 hy.2.2, tr y j j' k k hy.1.2 hy.2.2 hy.1.1 hy.1.1,
          gm_self hL' (𝟙 X') y hy.1.1, inv_one, _root_.mul_one, ← _root_.mul_assoc, ← Units.val_mul, mul_inv,
          mul_right_comm, inv_mul_cancel, _root_.one_mul])
    refine ⟨a, fun Z r z j h₁ h₂ => ?_⟩
    have hz : r z ∈ L'.U k ⊓ F ⁻¹ᵁ L.U j := ⟨h₂, h₁⟩
    exact (gs_res r z inf_le_left hz a).symm.trans ((congrArg (gs r z _) (ha j)).trans (hu Z r z j hz))
  choose a ha using glue
  refine ⟨⟨a, fun k k' => fn_ext fun y hy => ?_⟩, fun Z r z j k h₁ h₂ => ?_⟩
  · obtain ⟨j, hj⟩ := exists_chart hL (F y)
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, ha k _ _ y j hj hy.1, ha k' _ _ y j hj hy.2,
      tr y j j k k' hj hj hy.1 hy.2, gm_self hL F y hj, _root_.one_mul, mul_inv, inv_inv, Units.val_mul, _root_.mul_assoc]
  · show _ = _ * gs r z _ (a k)
    rw [ha k Z r z j h₁ h₂, Units.mul_inv_cancel_left]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor

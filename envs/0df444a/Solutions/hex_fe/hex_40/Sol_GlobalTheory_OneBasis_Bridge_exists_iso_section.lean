-- Prove2me | solution 1 for GlobalTheory.OneBasis.Bridge.exists_iso_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:02:08.312857+00:00
-- url     : https://prove2.me/submissions/400e9cbc-a7ea-4b81-bce0-64a6c0cc3104

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Bridge
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
variable {X X' X₁ X₂ Y Y' : Scheme.{0}}
namespace GlobalTheory.OneBasis.Bridge
theorem _root_.solution {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (w₀ : LB.Iso (L₁.pull f₁) (L₂.pull f₂)) (hw : w₀.IsGen) (g : X₁ ⟶ Y) (hg : g ≫ f₁ = 𝟙 _) :
    ∃ w₁ : LB.Iso L₁ (L₂.pull (g ≫ f₂)), PGen w₁ ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X₁) (z : Z) (j : L₂.ι) (i : L₁.ι),
      (g ≫ f₂) (r z) ∈ L₂.U j → r z ∈ L₁.U i → gw w₁ r z j i = GlobalTheory.BoxExpansion.pw w₀ (r ≫ g) z i j := by
  have hpt : ∀ x : X₁, f₁ (g x) = x := fun x => congrArg (fun q => q x) hg
  have le : ∀ (J : PUnit → L₂.ι) (i : L₁.ι), (L₂.pull (g ≫ f₂)).U J ⊓ L₁.U i ≤
      g ⁻¹ᵁ ((L₂.pull f₂).U J ⊓ (L₁.pull f₁).U (fun _ => i)) := fun J i x hx =>
    ⟨mem_pull.2 (mem_pull₂.1 hx.1), mem_pull.2 (by rw [hpt]; exact hx.2)⟩
  let w₁ : LB.Iso L₁ (L₂.pull (g ≫ f₂)) := ⟨fun p => res (le p.1 p.2) (pullU g _ (w₀.s (p.1, fun _ => p.2)))⟩
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ X₁) (z : Z) (j : L₂.ι) (i : L₁.ι),
      (g ≫ f₂) (r z) ∈ L₂.U j → r z ∈ L₁.U i → gw w₁ r z j i = GlobalTheory.BoxExpansion.pw w₀ (r ≫ g) z i j :=
    fun Z r z j i hj hi => by
      have hm : r z ∈ (L₂.pull (g ≫ f₂)).U (fun _ => j) ⊓ L₁.U i := ⟨mem_pull.2 hj, hi⟩
      exact (gm_res r z (le _ _) hm _).trans (gm_pull r g z _ (le _ _ hm) _)
  refine ⟨w₁, fun Z r z j j' i i' hj hj' hi hi' => ?_, key⟩
  have := GlobalTheory.BoxExpansion.pw_trans hw (r ≫ g) z (j₁ := i) (j₁' := i') (j₂ := j) (j₂' := j')
    (by show f₁ (g (r z)) ∈ _; rw [hpt]; exact hi) (by show f₁ (g (r z)) ∈ _; rw [hpt]; exact hi') hj hj'
  rw [Category.assoc, Category.assoc, hg, Category.comp_id] at this
  rw [key Z r z j i hj hi, key Z r z j' i' hj' hi', this]
end GlobalTheory.OneBasis.Bridge

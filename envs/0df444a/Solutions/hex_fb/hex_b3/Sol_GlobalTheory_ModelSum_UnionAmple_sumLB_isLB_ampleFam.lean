-- Prove2me | solution 1 for GlobalTheory.ModelSum.UnionAmple.sumLB_isLB_ampleFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:24.457607+00:00
-- url     : https://prove2.me/submissions/7756ea15-987c-42f3-af75-77b46ad2cd05

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
import Theorems.hex_49.hex_08.Thm_GlobalTheory_ModelSum_UnionAmple_gm_id_of_gm
import Theorems.hex_a9.hex_ee.Thm_GlobalTheory_ModelSum_UnionAmple_part_left
import Theorems.hex_78.hex_ec.Thm_GlobalTheory_ModelSum_UnionAmple_part_right
import Theorems.hex_3a.hex_8a.Thm_GlobalTheory_ModelSum_UnionAmple_Part_cocycle
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_ModelSum_UnionAmple_Part_ample_at
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}
namespace GlobalTheory.ModelSum.UnionAmple
theorem _root_.solution : ∀ (Z Z₁ Z₂ : Scheme.{0}) (f₁ : Z₁ ⟶ Z) (f₂ : Z₂ ⟶ Z) [IsOpenImmersion f₁]
    [IsOpenImmersion f₂] (A₁ : LB Z₁) (A₂ : LB Z₂), IsCompl (Set.range f₁) (Set.range f₂) → A₁.IsLB → A₂.IsLB →
    AmpleFam A₁ → AmpleFam A₂ →
    (sumLB (pushLB f₁ A₁) (pushLB f₂ A₂)).IsLB ∧ AmpleFam (sumLB (pushLB f₁ A₁) (pushLB f₂ A₂)) := by
  intro Z Z₁ Z₂ f₁ f₂ _ _ A₁ A₂ hc h₁ h₂ a₁ a₂
  have dj : ∀ y₁ y₂, f₁ y₁ ≠ f₂ y₂ := fun y₁ y₂ e =>
    Set.disjoint_left.1 hc.disjoint ⟨y₁, rfl⟩ ⟨y₂, e.symm⟩
  have cov : ∀ x : Z, (∃ y, f₁ y = x) ∨ ∃ y, f₂ y = x := fun x =>
    show x ∈ Set.range f₁ ⊔ Set.range f₂ from hc.sup_eq_top.ge trivial
  have P₁ := part_left f₁ A₁ (pushLB f₂ A₂) fun p y ⟨y', _, e⟩ => dj y y' e.symm
  have P₂ := part_right f₂ A₂ (pushLB f₁ A₁) fun p y ⟨y', _, e⟩ => dj y' y e
  set C := sumLB (pushLB f₁ A₁) (pushLB f₂ A₂)
  have co : ∀ (x : Z) (p q r : C.ι), x ∈ C.U p → x ∈ C.U q → x ∈ C.U r →
      gm (𝟙 Z) x _ (C.g p q) * gm (𝟙 Z) x _ (C.g q r) = gm (𝟙 Z) x _ (C.g p r) := by
    intro x p q r hp hq hr
    have hm : x ∈ C.U p ⊓ C.U q ⊓ C.U r := ⟨⟨hp, hq⟩, hr⟩
    have l1 : C.U p ⊓ C.U q ⊓ C.U r ≤ C.U p ⊓ C.U q := inf_le_left
    have l2 : C.U p ⊓ C.U q ⊓ C.U r ≤ C.U q ⊓ C.U r := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have l3 : C.U p ⊓ C.U q ⊓ C.U r ≤ C.U p ⊓ C.U r := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    rw [← gm_res (𝟙 Z) x l1 hm, ← gm_res (𝟙 Z) x l2 hm, ← gm_res (𝟙 Z) x l3 hm, ← map_mul]
    rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · apply gm_id_of_gm f₁ y hm
      rw [map_mul, gm_res _ y l1 hm, gm_res _ y l2 hm, gm_res _ y l3 hm]
      exact P₁.cocycle h₁ y hp hq hr
    · apply gm_id_of_gm f₂ y hm
      rw [map_mul, gm_res _ y l1 hm, gm_res _ y l2 hm, gm_res _ y l3 hm]
      exact P₂.cocycle h₂ y hp hq hr
  refine ⟨⟨top_le_iff.1 fun x _ => ?_, fun p => unit_ext fun x hx => ?_, fun p q r => unit_ext fun x hx => ?_⟩,
    fun x => ?_⟩
  · rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨i, hi⟩ := exists_chart h₁ y
      exact Opens.mem_iSup.2 ⟨_, (P₁.mem i y).2 hi⟩
    · obtain ⟨i, hi⟩ := exists_chart h₂ y
      exact Opens.mem_iSup.2 ⟨_, (P₂.mem i y).2 hi⟩
  · rw [gm_res _ x _ hx, map_one]
    exact mul_eq_left.1 (co x p p p hx hx hx)
  · rw [map_mul, gm_res _ x _ hx, gm_res _ x _ hx, gm_res _ x _ hx]
    exact co x p q r hx.1.1 hx.1.2 hx.2
  · rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact P₁.ample_at a₁ y
    · exact P₂.ample_at a₂ y
end GlobalTheory.ModelSum.UnionAmple

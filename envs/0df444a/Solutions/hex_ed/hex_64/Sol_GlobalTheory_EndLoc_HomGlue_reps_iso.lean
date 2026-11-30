-- Prove2me | solution 1 for GlobalTheory.EndLoc.HomGlue.reps_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:43:14.06969+00:00
-- url     : https://prove2.me/submissions/d4e825c3-325c-405a-bfc4-213787fd05d6

import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
import Definitions.hex_71.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtCoverStatement
import Definitions.hex_5c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueDataStatement
import Definitions.hex_a1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueWitStatement
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRepUniversalStatement
import Definitions.hex_04.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixRepOfUniversalStatement
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlue
import Theorems.hex_48.hex_8f.Thm_GlobalTheory_EndLoc_HomGlue_Pt_ofGroupPullbackData_base
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.HomGlue.Pt.ofGroupPullbackData_base
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomGlue
namespace GlobalTheory.EndLoc.HomGlue
theorem _root_.solution : ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left) (hL : L.IsLB) (hM : M.IsLB) (X : Scheme.{0}) (u : HomGlue.Pt A B L M X), (∀ (Z : Scheme.{0}) (x : HomGlue.Pt A B L M Z), ∃! c : Z ⟶ X, u.map hL hM c = x) → ∀ (W : S.Opens) (T : Scheme.{0}) (y : HomGlue.Pt A B L M T) (πT : T ⟶ W), y.t = πT ≫ W.ι → (∀ (Z : Scheme.{0}) (x : HomGlue.Pt A B L M Z) (b : Z ⟶ W), x.t = b ≫ W.ι → ∃! c : Z ⟶ T, y.map hL hM c = x) → ∃ e : T ≅ (u.t ⁻¹ᵁ W).toScheme, e.hom ≫ (u.t ∣_ W) = πT := by
  intro S A B _ _ L M hL hM X u hu W T y πT hy hloc
  obtain ⟨c, hc, -⟩ := hu T y
  have hcW : Set.range c ⊆ ((u.t ⁻¹ᵁ W).ι).opensRange := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.opensRange_ι]
    show u.t (c z) ∈ W
    have e : c ≫ u.t = πT ≫ W.ι := by rw [← hy, ← hc]; rfl
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
    exact (πT z).2
  let c' := IsOpenImmersion.lift (u.t ⁻¹ᵁ W).ι c (by simpa using hcW)
  have hc' : c' ≫ (u.t ⁻¹ᵁ W).ι = c := IsOpenImmersion.lift_fac _ _ _
  have hx : (u.map hL hM (u.t ⁻¹ᵁ W).ι).t = (u.t ∣_ W) ≫ W.ι := by
    rw [HomGlue.Pt.map_t, morphismRestrict_ι]
  obtain ⟨d, hd, -⟩ := hloc _ (u.map hL hM (u.t ⁻¹ᵁ W).ι) (u.t ∣_ W) hx
  have h1 : c' ≫ d = 𝟙 T := by
    refine (hloc T y πT hy).unique ?_ ?_
    · rw [HomGlue.Pt.map_comp, hd, ← HomGlue.Pt.map_comp, hc', hc]
    · exact HomGlue.Pt.map_id hL hM y
  have h2 : d ≫ c' = 𝟙 _ := by
    have : d ≫ c = (u.t ⁻¹ᵁ W).ι := (hu _ (u.map hL hM (u.t ⁻¹ᵁ W).ι)).unique
      (by rw [HomGlue.Pt.map_comp, hc, hd]) rfl
    rw [← cancel_mono (u.t ⁻¹ᵁ W).ι, Category.assoc, hc', this, Category.id_comp]
  refine ⟨⟨c', d, h1, h2⟩, ?_⟩
  show c' ≫ (u.t ∣_ W) = πT
  rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hc', ← hy, ← hc]
  rfl
end GlobalTheory.EndLoc.HomGlue

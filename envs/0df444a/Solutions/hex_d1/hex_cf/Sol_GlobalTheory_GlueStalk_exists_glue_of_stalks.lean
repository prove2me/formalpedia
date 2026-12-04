-- Prove2me | solution 1 for GlobalTheory.GlueStalk.exists_glue_of_stalks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:35.134619+00:00
-- url     : https://prove2.me/submissions/5a98e5fc-96a7-4b6f-a660-25628922041a

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMorphismOfStalkMaps
import Theorems.hex_84.hex_f0.Thm_GlobalTheory_GlueStalk_isDominant_fromSpecStalk_of_isIntegral
import Theorems.hex_00.hex_0c.Thm_GlobalTheory_GlueStalk_fromSpecStalk_generic
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GlueStalk
namespace GlobalTheory.GlueStalk
theorem _root_.solution : ∀ (B T S : Scheme.{0}) (t : T ⟶ B) (s : S ⟶ B) (h : ∀ x : T, Spec (T.presheaf.stalk x) ⟶ S), LocallyOfFiniteType s → IsSeparated s → IsLocallyNoetherian T → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme T → (∀ x, h x ≫ s = T.fromSpecStalk x ≫ t) → (∀ (x ξ : T) (e : ξ ⤳ x), (∀ y, y ⤳ ξ → y = ξ) → Spec.map (T.presheaf.stalkSpecializes e) ≫ h x = h ξ) → ∃ g : T ⟶ S, ∀ x, T.fromSpecStalk x ≫ g = h x := by
  intro B T S t s h _ _ _ hn hs H
  have : GlobalTheory.IsNormalScheme T := GlobalTheory.IsNormalScheme.of_pred hn
  have loc : ∀ x : T, ∃ (V : T.Opens) (hx : x ∈ V) (f : V.toScheme ⟶ S), IsIntegral V ∧
      V.fromSpecStalkOfMem x hx ≫ f = h x ∧ f ≫ s = V.ι ≫ t := fun x => by
    obtain ⟨U, hU, f, h₁, h₂⟩ := spread_out_of_isGermInjective' t s (h x) (hs x)
    let Z : irreducibleComponents T := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ U ⊓ GlobalTheory.IsNormalScheme.component Z := ⟨hU, mem_irreducibleComponent⟩
    have : Nonempty (U ⊓ GlobalTheory.IsNormalScheme.component Z).toScheme := ⟨⟨x, hx⟩⟩
    refine ⟨_, hx, T.homOfLE inf_le_left ≫ f, isIntegral_of_isOpenImmersion (T.homOfLE inf_le_right), ?_, ?_⟩
    · rw [h₁, ← Category.assoc]
      congr 1
      rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    · rw [Category.assoc, h₂, Scheme.homOfLE_ι_assoc]
  choose V hx f hi h₁ h₂ using loc
  have hc : ⨆ x, V x = ⊤ := top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  have key : ∀ x y, pullback.fst (V x).ι (V y).ι ≫ f x = pullback.snd (V x).ι (V y).ι ≫ f y := fun x y => by
    have := hi x
    have := hi y
    cases isEmpty_or_nonempty ↥(pullback (V x).ι (V y).ι) with
    | inl _ => exact (isInitialOfIsEmpty (X := pullback (V x).ι (V y).ι)).hom_ext _ _
    | inr _ =>
      have : IsIntegral (pullback (V x).ι (V y).ι) := isIntegral_of_isOpenImmersion (pullback.fst (V x).ι (V y).ι)
      have := isDominant_fromSpecStalk_of_isIntegral _ (genericPoint ↥(pullback (V x).ι (V y).ι))
      refine ext_of_isDominant_of_isSeparated s ?_
        ((pullback (V x).ι (V y).ι).fromSpecStalk (genericPoint _)) ?_
      · rw [Category.assoc, Category.assoc, h₂, h₂, pullback.condition_assoc]
      · exact (fromSpecStalk_generic h H (V x) (hx x) (f x) (h₁ x) _ _ rfl).trans
          (fromSpecStalk_generic h H (V y) (hx y) (f y) (h₁ y) _ _ pullback.condition.symm).symm
  refine ⟨(T.openCoverOfIsOpenCover V hc).glueMorphisms f key, fun x => ?_⟩
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι (V x) x (hx x), Category.assoc, ← h₁ x]
  exact congrArg (_ ≫ ·) (Scheme.Cover.ι_glueMorphisms (T.openCoverOfIsOpenCover V hc) f key x)
end GlobalTheory.GlueStalk

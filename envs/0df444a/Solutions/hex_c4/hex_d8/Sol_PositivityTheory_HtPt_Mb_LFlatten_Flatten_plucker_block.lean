-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.plucker_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:53.393707+00:00
-- url     : https://prove2.me/submissions/05922882-bca6-4288-a514-3a51c1189958

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
import Theorems.hex_76.hex_10.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_exists_det_ne
import Theorems.hex_5c.hex_ee.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_dominant_minor
import Theorems.hex_01.hex_f0.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_vb_on
import Theorems.hex_e7.hex_52.Thm_PositivityTheory_HtPt_Ma_reg_local
import Theorems.hex_c6.hex_8c.Thm_PositivityTheory_HtPt_Ma_serre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω)
    (M : PModel o x) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E) (V : Submodule Ω E)
    [FiniteDimensional Ω V] (hcoh : L.IsCohOn Set.univ) (hgen : ∀ p, Submodule.span Ω (L p : Set E) = V) :
    ∃ (κ' : Type) (_ : Finite κ') (w : κ' → Ω), (∃ l, w l ≠ 0) ∧
      (∀ p : Cpt M.ξ, (∃ (r : ℕ) (b : Fin r → E), L.IsFrameAt b p) → ∃ l, InChart M.ξ w l p) ∧
      ∀ (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω')
        (F : Type) [AddCommGroup F] [Module Ω' F] (j : E →+ F), IsExtOver i j →
        (L.pullLoc ξ' i j).IsVBOn {p' | p' ∈ ctrSet o x i ξ' ∧ ∃ l, InChart ξ' (fun l => i (w l)) l p'}
          (Module.finrank Ω V) (Submodule.span Ω' (j '' (V : Set E))) := by
  obtain ⟨d, n, z, hz⟩ := PositivityTheory.HtPt.Ma.serre o Ω κ x M E L hcoh
  let p₀ : Cpt M.ξ := ⟨genPt M.ξ, specializes_refl _⟩
  obtain ⟨c₀, hc₀⟩ := M.tie.cover p₀
  have hzV : ∀ k, z k ∈ V := by
    intro k
    rw [← hgen p₀]
    have h1 : (x c₀ ^ d)⁻¹ • z k ∈ L p₀ := by
      rw [hz c₀ p₀ hc₀]
      exact Submodule.subset_span ⟨k, rfl⟩
    have h2 : (x c₀ ^ d)⁻¹ • z k ∈ Submodule.span Ω (L p₀ : Set E) := Submodule.subset_span h1
    have h3 := Submodule.smul_mem (Submodule.span Ω (L p₀ : Set E)) (x c₀ ^ d) h2
    rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hc₀.1), one_smul] at h3
  have hspanE : Submodule.span Ω (Set.range z) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hzV k
    · rw [← hgen p₀, hz c₀ p₀ hc₀, Submodule.span_span_of_tower, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let zV : Fin n → V := fun k => ⟨z k, hzV k⟩
  have hspanV : Submodule.span Ω (Set.range zV) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact hspanE
  let b₀ := Module.finBasis Ω V
  refine ⟨Fin (Module.finrank Ω V) → Fin n, inferInstance, fun l => b₀.det (zV ∘ l), ?_, ?_, ?_⟩
  · exact exists_det_ne b₀ zV hspanV
  · rintro p ⟨r', b, hbli, hbL⟩
    obtain ⟨c, hc⟩ := M.tie.cover p
    have hV' : Submodule.span Ω (Set.range b) = V := by
      rw [← hgen p, hbL, Submodule.span_span_of_tower]
    have hloc : IsLocalRing (regAt M.ξ p) := (PositivityTheory.HtPt.Ma.reg_local _ _ M.ξ).1 p
    have hsp : Submodule.span (regAt M.ξ p) (Set.range fun k => (x c ^ d)⁻¹ • ((zV k : V) : E)) =
        Submodule.span (regAt M.ξ p) (Set.range b) := by
      rw [← hbL]
      exact (hz c p hc).symm
    obtain ⟨l, hl, hl2⟩ := dominant_minor (regAt M.ξ p) V b₀ zV (inv_ne_zero (pow_ne_zero _ hc.1)) b hbli hV' hsp
    exact ⟨l, show _ ∧ _ from ⟨hl, hl2⟩⟩
  · intro X' Ω' _ ξ' i F _ _ j hj
    exact vb_on M L V hcoh b₀ zV (fun c p hc => hz c p hc) ξ' i j hj
end PositivityTheory.HtPt.Mb.LFlatten.Flatten

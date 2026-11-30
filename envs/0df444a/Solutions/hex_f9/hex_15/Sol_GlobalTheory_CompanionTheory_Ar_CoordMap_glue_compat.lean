-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.glue_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:28.577133+00:00
-- url     : https://prove2.me/submissions/382c034a-6101-444f-bc7d-872ddb11be4b

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_e2.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_open_data
import Theorems.hex_b7.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_open_iff
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_of_inChart
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_ext_of_land

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (hg' : IsCptGen ξ') (hall : ∀ q, genPt ξ' ⤳ q) {c d : κ}
    (V₁ V₂ : X'.Opens) (ζ₁ : Spec (CommRingCat.of Ω') ⟶ V₁.toScheme)
    (ζ₂ : Spec (CommRingCat.of Ω') ⟶ V₂.toScheme) (hζ₁ : ζ₁ ≫ V₁.ι = ξ') (hζ₂ : ζ₂ ≫ V₂.ι = ξ')
    (hV₁ : ∀ q, q ∈ V₁ → InChart ξ' (fun k => i (x k)) c ⟨q, hall q⟩)
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁)
    (hmem₁ : ∀ q, q ∈ U₁ ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩)
    (G₁ : V₁.toScheme ⟶ X) (G₂ : V₂.toScheme ⟶ X) (hG₁ : ∀ w, G₁ w ∈ U₁)
    (hG₂ : ∀ w, ∃ h : genPt ξ ⤳ G₂ w, InChart ξ x d ⟨G₂ w, h⟩)
    (hd₁ : Dominates ζ₁ ξ G₁ i) (hd₂ : Dominates ζ₂ ξ G₂ i) :
    pullback.fst V₁.ι V₂.ι ≫ G₁ = pullback.snd V₁.ι V₂.ι ≫ G₂ := by
  obtain ⟨hg₂, hall₂⟩ := open_data V₂.ι hζ₂ hg' hall
  let ζP : Spec (CommRingCat.of Ω') ⟶ pullback V₁.ι V₂.ι :=
    pullback.lift ζ₁ ζ₂ (hζ₁.trans hζ₂.symm)
  have hπ : ζP ≫ (pullback.fst V₁.ι V₂.ι ≫ V₁.ι) = ξ' :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V₁.ι) (pullback.lift_fst _ _ _)).trans hζ₁)
  obtain ⟨hgP, hallP⟩ := open_data (pullback.fst V₁.ι V₂.ι ≫ V₁.ι) hπ hg' hall
  refine ext_of_land hgP hallP U₁ hU₁ _ _ (fun w => ?_) (fun w => ?_) ?_
  · exact hG₁ _
  · have hw : V₂.ι (pullback.snd V₁.ι V₂.ι w) = V₁.ι (pullback.fst V₁.ι V₂.ι w) := by
      have := congrArg (fun m : pullback V₁.ι V₂.ι ⟶ X' => m w) (pullback.condition (f := V₁.ι) (g := V₂.ι))
      simpa using this.symm
    have hin₁ : V₂.ι (pullback.snd V₁.ι V₂.ι w) ∈ V₁ := by
      rw [hw]; exact (pullback.fst V₁.ι V₂.ι w).2
    set w₂ := pullback.snd V₁.ι V₂.ι w with hw₂
    have hc := hV₁ _ hin₁
    have hc' := (inChart_open_iff V₂.ι hζ₂ _ c w₂ (hall₂ w₂) (hall _)).2 hc
    obtain ⟨h, hin⟩ := hG₂ w₂
    exact (hmem₁ _).2 ⟨h, inChart_of_inChart hd₂ hg₂ ⟨w₂, hall₂ w₂⟩ h c d hin hc'⟩
  · have e₁ : ζP ≫ pullback.fst V₁.ι V₂.ι = ζ₁ := pullback.lift_fst _ _ _
    have e₂ : ζP ≫ pullback.snd V₁.ι V₂.ι = ζ₂ := pullback.lift_snd _ _ _
    rw [reassoc_of% e₁, reassoc_of% e₂]
    exact hd₁.trans hd₂.symm
end GlobalTheory.CompanionTheory.Ar.CoordMap

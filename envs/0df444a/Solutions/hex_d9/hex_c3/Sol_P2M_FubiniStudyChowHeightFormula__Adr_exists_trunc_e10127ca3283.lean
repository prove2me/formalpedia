-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:47:03.10753+00:00
-- url     : https://prove2.me/submissions/352d360a-42e5-4395-91d2-bafaec9ffb6d

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_73.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdjOne
import Theorems.hex_0a.hex_3d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96
import Theorems.hex_ae.hex_c2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_hom_ext_f153c4658b85
import Theorems.hex_2c.hex_4c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ring_trunc_a089fa128aa7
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (S : Thick (dp0 R) s) (hS : InN κ S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Thick (dp0 R) s) (i : S ⟶ P), InN κ P ∧ IsLev P.δ n ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V), ∃! ψ : P ⟶ V, i ≫ ψ = φ := by
  obtain ⟨A, _, a, JA, θ, ha, hlev, hext, hsurj, huniv⟩ := ring_trunc κ (algebraMap R S.B) S.δ hS n hn
  have hnil : IsNilDP θ := Fil.nil_of_lev hlev
  refine ⟨push S a θ ha hnil, pushHom S a θ ha hnil, hext, hlev, ?_⟩
  intro V hV φ
  obtain ⟨G, hG, hGa⟩ := huniv V.B V.J V.δ hV (φ.φ : S.B →+* V.B) φ.dp
  refine ⟨pushDesc S a θ ha hnil φ G hG hGa, ?_, ?_⟩
  · refine Thick.hom_ext fun b ↦ ?_
    rw [Thick.comp_φ]
    exact DFunLike.congr_fun hGa b
  · intro ψ hψ
    refine Thick.hom_ext fun x ↦ ?_
    obtain ⟨b, rfl⟩ := hsurj x
    have h1 := Thick.comp_φ (pushHom S a θ ha hnil) ψ b
    rw [hψ] at h1
    have h2 : G (a b) = φ.φ b := DFunLike.congr_fun hGa b
    exact h1.symm.trans h2.symm
end FubiniStudyChowHeightFormula₂.Adr

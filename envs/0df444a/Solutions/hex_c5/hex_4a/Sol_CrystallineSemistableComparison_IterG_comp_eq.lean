-- Prove2me | solution 1 for CrystallineSemistableComparison.IterG.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:34.577636+00:00
-- url     : https://prove2.me/submissions/f4f39db6-b691-49cc-a6e8-aba7e06ed6ed

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
import Theorems.hex_b2.hex_31.Thm_CrystallineSemistableComparison_cr_pull_eq
import Theorems.hex_b5.hex_6c.Thm_CrystallineSemistableComparison_pt_id
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.IterG
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
namespace CrystallineSemistableComparison.IterG
theorem _root_.solution {κ₁ κ₂ : O →+* b.R ⧸ b.I} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
    (ptA : F.ptK κ₂ ⟶ F.ptK κ₁) (dA : IsDPMorphism b.γ b.γ (RingHom.id b.R))
    (strA : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀) (r : b.R),
      (ptA.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (RingHom.id b.R r)))
    (hA : ∀ a, RingHom.id b.R (c a) = c (RingHom.id Λ a))
    {σb : b.R →+* b.R} (dσ : IsDPMorphism b.γ b.γ σb) (ptB : F.ptK κ₁ ⟶ F.ptK κ₂)
    (strB : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₁).obj B₀) (r : b.R),
      (ptB.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (σb r)))
    (P : F.ptK κ₂ ⟶ F.ptK κ₂) (strP : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (σb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, σb (c a) = c (σ₀ a))
    (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀), (ptB.app B₀ (ptA.app B₀ y)).1.2 = (P.app B₀ y).1.2)
    (j : ℕ) (x : CH.H (B.OM (F.cr b ht κ₂) c) j) :
    (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₁) (κ' := κ₂) (RingHom.id b.R) rfl dA ptA strA)
        (RingHom.id Λ) hA).pull j
      ((B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₁) σb rfl dσ ptB strB) σ₀ hc).pull j x) =
    (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₂) σb rfl dσ P strP) σ₀ hc).pull j x := by
  refine (pull_pull σ₀ (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₁) σb rfl dσ ptB strB) σ₀ hc) (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₁) (κ' := κ₂) (RingHom.id b.R) rfl dA ptA strA) (RingHom.id Λ) hA) j x).trans ?_
  exact cr_pull_eq ((B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₁) σb rfl dσ ptB strB) σ₀ hc).comp (σ'' := σ₀) (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₁) (κ' := κ₂) (RingHom.id b.R) rfl dA ptA strA) (RingHom.id Λ) hA)) (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₂) σb rfl dσ P strP) σ₀ hc)
    (fun T => crHom (RingHom.id _) (fun _ => rfl) (DPMorphism.id _).isDPMorphism fun h => (pt_id _ h _).trans (hpt _ T.y))
    (fun _ _ => rfl) (fun _ _ => rfl) j x
end CrystallineSemistableComparison.IterG

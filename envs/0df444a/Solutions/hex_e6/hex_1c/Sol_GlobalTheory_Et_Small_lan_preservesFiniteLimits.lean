-- Prove2me | solution 1 for GlobalTheory.Et.Small.lan_preservesFiniteLimits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:32.786858+00:00
-- url     : https://prove2.me/submissions/9318d24d-25ba-45ab-a8b3-066926c05f36

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.Et.Small
theorem _root_.solution {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (E : Type u₃) [Category.{v₃} E] [HasFiniteLimits E] (F : C ⥤ D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E]
    (h : ∀ X : D, HasExactColimitsOfShape (CostructuredArrow F X) E) :
    PreservesFiniteLimits (F.lan : (C ⥤ E) ⥤ D ⥤ E) := by
  have e (X : D) : F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
    NatIso.ofComponents (fun G =>
      IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
        intro T
        have h₁ := fun (G : C ⥤ E) => IsColimit.comp_coconePointUniqueUpToIso_hom
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
        have h₂ := congr_app (F.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (F.lan : (C ⥤ E) ⥤ D ⥤ E) J
  intro K
  have := (h K).preservesFiniteLimits
  exact preservesLimitsOfShape_of_natIso (e K).symm
end GlobalTheory.Et.Small

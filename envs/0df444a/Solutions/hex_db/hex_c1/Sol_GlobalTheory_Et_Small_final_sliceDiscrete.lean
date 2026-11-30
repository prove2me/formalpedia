-- Prove2me | solution 1 for GlobalTheory.Et.Small.final_sliceDiscrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:27.004362+00:00
-- url     : https://prove2.me/submissions/47f277fd-b3be-4038-8c71-5df45ebaf596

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
namespace GlobalTheory.Et.Small
theorem _root_.solution {C : Type u₁} [Category.{v₁} C] (X : C) (U : Cᵒᵖ) : (sliceDiscrete X U).Final where
  out T := by
    have key (f : U.unop ⟶ X) (φ : T ⟶ (sliceDiscrete X U).obj ⟨f⟩) : φ.left.unop.left = T.hom.unop := by
      have := congrArg Quiver.Hom.unop (CostructuredArrow.w φ)
      exact (Category.id_comp _).symm.trans this
    have : Nonempty (StructuredArrow T (sliceDiscrete X U)) :=
      ⟨StructuredArrow.mk (Y := ⟨T.hom.unop ≫ T.left.unop.hom⟩)
        (CostructuredArrow.homMk (Over.homMk (U := Over.mk _) T.hom.unop rfl).op (Category.comp_id _))⟩
    refine zigzag_isConnected fun j₁ j₂ => ?_
    obtain ⟨⟨⟨⟩⟩, ⟨f₁⟩, φ₁⟩ := j₁
    obtain ⟨⟨⟨⟩⟩, ⟨f₂⟩, φ₂⟩ := j₂
    have h₁ : f₁ = T.hom.unop ≫ T.left.unop.hom := by
      rw [← key f₁ φ₁]; exact (Over.w φ₁.left.unop).symm
    have h₂ : f₂ = T.hom.unop ≫ T.left.unop.hom := by
      rw [← key f₂ φ₂]; exact (Over.w φ₂.left.unop).symm
    obtain rfl : f₁ = f₂ := h₁.trans h₂.symm
    obtain rfl : φ₁ = φ₂ := by
      apply CostructuredArrow.hom_ext
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact (key f₁ φ₁).trans (key f₁ φ₂).symm
    exact Zigzag.refl _
end GlobalTheory.Et.Small

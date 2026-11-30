-- Prove2me | Theorems.hex_21.hex_c3.Thm_GlobalTheory_T_affineHilbertBaseChange_appLE_comp_specTensor
-- name    : GlobalTheory.T.affineHilbertBaseChange_appLE_comp_specTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:05.678396+00:00
-- url     : https://prove2.me/theorems/21c39b3f-9e2b-4e56-9b16-e8aa8bd7bee7
-- title:
--   T: affine Hilbert Base Change app LE comp spec Tensor
-- statement:
--   The T construction uses the affine Hilbert Base Change app LE comp spec Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertBaseChangeAppLECompSpecTensorStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertBaseChangeAppLECompSpecTensorStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensor
import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_ef.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineHilbertBaseChange_appLE_comp_specTensor : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.Opens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∀ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U → ((GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h).appLE ⊤ ((pullback.snd (GlobalTheory.HilbAff.str A B) (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)))) ⁻¹ᵁ U) (by simp)).hom.comp (GlobalTheory.HilbAff.psi A B C) = (GlobalTheory.HilbAff.theta A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).comp (Algebra.TensorProduct.map φ (AlgHom.id A B)).toRingHom := by sorry

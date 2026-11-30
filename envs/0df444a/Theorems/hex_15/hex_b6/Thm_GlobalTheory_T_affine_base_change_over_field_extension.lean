-- Prove2me | Theorems.hex_15.hex_b6.Thm_GlobalTheory_T_affine_base_change_over_field_extension
-- name    : GlobalTheory.T.affine_base_change_over_field_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:03.573923+00:00
-- url     : https://prove2.me/theorems/15b617dd-e6e6-4ac4-9f32-8cdb0df98aed
-- title:
--   T: affine base change over field extension
-- statement:
--   The T construction uses the affine base change over field extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineBaseChangeOverFieldExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineBaseChangeOverFieldExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineBaseChangeOverFieldExtension
import Mathlib
import Definitions.hex_52.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineBaseChangeOverFieldExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affine_base_change_over_field_extension : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (X X' : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of K)) (π : X' ⟶ X), IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))) → ∀ V : X.Opens, IsAffineOpen V → letI : Algebra k Γ(X, V) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra; IsAffineOpen (π ⁻¹ᵁ V) ∧ ∃ e : K ⊗[k] Γ(X, V) ≃+* Γ(X', π ⁻¹ᵁ V), (∀ a, e (1 ⊗ₜ a) = (π.app V).hom a) ∧ ∀ c : K, e (c ⊗ₜ 1) = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f'.appLE ⊤ (π ⁻¹ᵁ V) le_top).hom c := by sorry

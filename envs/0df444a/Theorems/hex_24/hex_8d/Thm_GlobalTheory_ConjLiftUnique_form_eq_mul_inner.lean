-- Prove2me | Theorems.hex_24.hex_8d.Thm_GlobalTheory_ConjLiftUnique_form_eq_mul_inner
-- name    : GlobalTheory.ConjLiftUnique.form_eq_mul_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:15:20.199949+00:00
-- url     : https://prove2.me/theorems/248d0aaa-f8ef-572f-9243-38362001c505
-- title:
--   Conj Lift Unique: form eq mul inner
-- statement:
--   The Conj Lift Unique construction uses the form eq mul inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormEqMulInner.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormEqMulInner.lean#L24-L54

import Mathlib
import Definitions.hex_0b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqConstMulProdInnerOfSlotwise
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ConjLiftUnique

theorem GlobalTheory.ConjLiftUnique.form_eq_mul_inner {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (g : I → E →ₗ[ℂ] E) (hu : ∀ k x y, ⟪g k x, g k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : ∀ U : Submodule ℂ E, (∀ k, ∀ x ∈ U, g k x ∈ U) → U = ⊥ ∨ U = ⊤)
    (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (hb : ∀ k x y, b (g k x) (g k y) = b x y) : ∃ c : ℂ, ∀ x y, b x y = c * ⟪x, y⟫_ℂ := by sorry

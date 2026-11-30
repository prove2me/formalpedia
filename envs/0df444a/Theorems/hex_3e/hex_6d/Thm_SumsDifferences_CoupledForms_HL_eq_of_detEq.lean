-- Prove2me | Theorems.hex_3e.hex_6d.Thm_SumsDifferences_CoupledForms_HL_eq_of_detEq
-- name    : SumsDifferences.CoupledForms.HL_eq_of_detEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:55:16.059906+00:00
-- url     : https://prove2.me/theorems/3e6d3c88-5888-4750-9e7c-f828014179fe
-- title:
--   Coupled Forms: HL eq of det Eq
-- statement:
--   The Coupled Forms construction uses the HL eq of det Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L190-L195
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L190-L195

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HL_eq_of_detEq {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l₁ l₂ : List V4} (h : detEq l₁ l₂ = true) : HL Γ l₁ = HL Γ l₂ := by sorry

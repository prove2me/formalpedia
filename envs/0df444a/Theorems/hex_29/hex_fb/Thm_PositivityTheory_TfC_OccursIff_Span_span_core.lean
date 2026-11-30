-- Prove2me | Theorems.hex_29.hex_fb.Thm_PositivityTheory_TfC_OccursIff_Span_span_core
-- name    : PositivityTheory.TfC.OccursIff.Span.span_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:23.752086+00:00
-- url     : https://prove2.me/theorems/29fb3f8d-83a5-425d-a45b-a0dc9981a7c4
-- title:
--   Span: span core
-- statement:
--   The Span construction uses the span core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccLocSpan.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccLocSpan.lean#L9-L56

import Mathlib
import Definitions.hex_77.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Restricted
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.RestrictedTensor
open scoped TensorProduct
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff PositivityTheory.TfC.OccursIff.Span

theorem PositivityTheory.TfC.OccursIff.Span.span_core {ι : Type} {W : ι → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)] (ξ : ∀ v, W v)
    {C W₁ W₂ H : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (E : C ≃ₗ[ℂ] W₁ ⊗[ℂ] W₂)
    (Te : W₂ ≃ₗ[ℂ] restrictedTensor ξ) (Φ : C →ₗ[ℂ] H) (u : H)
    (h : ∀ a (x : ∀ v, W v) (hx : IsRestricted ξ x),
      inner ℂ (Φ (E.symm (a ⊗ₜ Te.symm ⟨PiTensorProduct.tprod ℂ x, tprod_mem_restrictedTensor hx⟩))) u = 0)
    (c : C) : inner ℂ (Φ c) u = 0 := by sorry

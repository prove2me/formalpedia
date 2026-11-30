-- Prove2me | Theorems.hex_18.hex_6f.Thm_GlobalTheory_RealMult_SpanDual_isIntegral_of_stab
-- name    : GlobalTheory.RealMult.SpanDual.isIntegral_of_stab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:34.752845+00:00
-- url     : https://prove2.me/theorems/186ffa9f-7b96-592d-a705-bc19691cf52a
-- title:
--   Span Dual: is Integral of stab
-- statement:
--   The Span Dual construction uses the is Integral of stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L39-L64

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual

theorem GlobalTheory.RealMult.SpanDual.isIntegral_of_stab {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    (Λ : Submodule ℤ (Fin n → ℂ)) (e : Fin n → (F →+* ℝ))
    [DiscreteTopology Λ] (hspan : Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤) (s : F)
    (hs : ∀ l ∈ Λ, (fun j ↦ (e j s : ℂ) * l j) ∈ Λ) : IsIntegral ℤ s := by sorry

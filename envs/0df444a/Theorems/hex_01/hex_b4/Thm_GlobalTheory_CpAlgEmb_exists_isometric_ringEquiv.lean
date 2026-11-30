-- Prove2me | Theorems.hex_01.hex_b4.Thm_GlobalTheory_CpAlgEmb_exists_isometric_ringEquiv
-- name    : GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:47.661096+00:00
-- url     : https://prove2.me/theorems/01b4b4d6-2672-4049-99aa-e152dfa97e6d
-- title:
--   Cp Alg Emb: exists isometric ring Equiv
-- statement:
--   The Cp Alg Emb construction uses the exists isometric ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L66-L81

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CpAlgEmb

theorem GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv :
    ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
      (ι ι' : AlgebraicClosure F →+* ℂ_[p]), (∀ a, ‖ι a‖ = ‖ι' a‖) →
      ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a, σ (ι' a) = ι a := by sorry

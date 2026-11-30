-- Prove2me | Theorems.hex_2a.hex_dd.Thm_GlobalTheory_CurveCompletionG_exists_completion_embedding
-- name    : GlobalTheory.CurveCompletionG.exists_completion_embedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:53:38.051018+00:00
-- url     : https://prove2.me/theorems/2adde173-891f-43e1-9b0f-caf6f8aef2c1
-- title:
--   Curve Completion G: exists completion embedding
-- statement:
--   The Curve Completion G construction uses the exists completion embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompletionEmbedding.lean#L219-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompletionEmbedding.lean#L219-L256

import Mathlib
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletionG

theorem GlobalTheory.CurveCompletionG.exists_completion_embedding : ∀ (k A : Type) [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A),
    Q.IsMaximal → Q ≠ ⊥ → ∃ (σ : A →ₐ[k] PowerSeries k) (π : A), σ π = PowerSeries.X ∧
      Function.Injective σ ∧
      (∀ (m : ℕ) (u : A), u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ σ u) ∧
      ∀ (m : ℕ) (φ : PowerSeries k), ∃ u : A,
        (PowerSeries.X : PowerSeries k) ^ m ∣ φ - σ u := by sorry

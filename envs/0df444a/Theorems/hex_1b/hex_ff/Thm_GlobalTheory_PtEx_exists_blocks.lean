-- Prove2me | Theorems.hex_1b.hex_ff.Thm_GlobalTheory_PtEx_exists_blocks
-- name    : GlobalTheory.PtEx.exists_blocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:22:15.385003+00:00
-- url     : https://prove2.me/theorems/1bffc538-85c9-54e2-afa9-498352b398d3
-- title:
--   Pt Ex: exists blocks
-- statement:
--   The Pt Ex construction uses the exists blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L11-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L11-L81

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx

theorem GlobalTheory.PtEx.exists_blocks {K : Type} [Zero K] (n : ℕ) : ∀ (w : ℕ → ℕ) (d : ℕ → K), (∀ a < n, d a ≠ 0) →
    (∀ a < n, w a < n) → (∀ a < n, ∀ b < n, w a = w b → a = b) → (∀ v < n, ∃ a < n, w a = v) →
    (∀ a b, a < b → b < n → w a = w b + 1 → b = a + 1 ∧ d a = d b) →
    ∃ bs : List (K × ℕ), ((∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) ∧ (bs.map Prod.snd).sum = n) ∧
      ∀ a < n, ∀ b < n, Formalism.MainNotions.S.ptEntry bs a b = if a = w b then d b else 0 := by sorry

-- Prove2me | Theorems.hex_0c.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_cpt_nat
-- name    : Formalism.MainNotions.BridgeLemma.cpt_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:25.327134+00:00
-- url     : https://prove2.me/theorems/0cb6d8ef-8707-5902-8fe5-3a60254221cd
-- title:
--   Bridge Lemma: cpt nat
-- statement:
--   The Bridge Lemma construction uses the cpt nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellPt.lean#L9-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellPt.lean#L9-L110

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_4c.hex_9e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeLemma.cpt_nat {K : Type} [Field K] : ∀ (n : ℕ) (σ : ℕ → ℕ) (τ : ℕ → K),
    (∀ i, i < n → σ i < n) → (∀ i, i < n → ∀ j, j < n → σ i = σ j → i = j) → (∀ v, v < n → ∃ i, i < n ∧ σ i = v) →
    (∀ i, i < n → τ i ≠ 0) →
    (∀ c b, c < b → b < n → σ c = σ b + 1 → b = c + 1 ∧ τ b = τ c) →
    ∃ bs : List (K × ℕ), (∀ x ∈ bs, x.1 ≠ 0 ∧ 1 ≤ x.2) ∧ (bs.map Prod.snd).sum = n ∧
      ∀ a, a < n → ∀ b, b < n → ptEntry bs a b = if a = σ b then τ b else 0 := by sorry

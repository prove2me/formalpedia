-- Prove2me | Theorems.hex_39.hex_6a.Thm_GlobalTheory_TorFin_NilAdj_exists_smul_of_ker
-- name    : GlobalTheory.TorFin.NilAdj.exists_smul_of_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:16:19.895353+00:00
-- url     : https://prove2.me/theorems/396ae681-0afa-55cc-a4b2-56526e2fbd4b
-- title:
--   Nil Adj: exists smul of ker
-- statement:
--   The Nil Adj construction uses the exists smul of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilradicalAdjointExpStable.lean#L9-L25

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj

theorem GlobalTheory.TorFin.NilAdj.exists_smul_of_ker {n : ℕ} (ψ φ : Fin n → ℂ) (h : ∀ w, φ ⬝ᵥ w = 0 → ψ ⬝ᵥ w = 0) :
    ∃ b : ℂ, ψ = b • φ := by sorry

-- Prove2me | Theorems.hex_31.hex_3c.Thm_GlobalTheory_LogDescent_logExp_logSecAt
-- name    : GlobalTheory.LogDescent.logExp_logSecAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:06.415381+00:00
-- url     : https://prove2.me/theorems/313cee8a-facd-59f1-96a6-3576e917036d
-- title:
--   Log Descent: log Exp log Sec At
-- statement:
--   The Log Descent construction uses the log Exp log Sec At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L129-L136

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bb.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicDescentPunctPolydiscLogCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDescent
open Complex Topology
variable {n a : ℕ} {ρ : ℝ} {h : (Fin n → ℂ) → ℂ}

theorem GlobalTheory.LogDescent.logExp_logSecAt (z₀ z : Fin n → ℂ) (hz₀ : ∀ k : Fin n, (k : ℕ) < a → z₀ k ≠ 0)
    (hz : ∀ k : Fin n, (k : ℕ) < a → z k ≠ 0) : logExp a (logSecAt a z₀ z) = z := by sorry

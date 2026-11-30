-- Prove2me | Theorems.hex_0d.hex_9c.Thm_GlobalTheory_T_schwartz_linear_change
-- name    : GlobalTheory.T.schwartz_linear_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:37:02.373341+00:00
-- url     : https://prove2.me/theorems/0d9c306c-a596-5804-9a2e-2ec71ff3f596
-- title:
--   T: schwartz linear change
-- statement:
--   The T construction uses the schwartz linear change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzLinearChangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzLinearChangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_18.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzLinearChange
import Mathlib
import Definitions.hex_7c.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzLinearChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_linear_change : ∀ (m n : ℕ) (c : ℂ) (a : Matrix (Fin n) (Fin n) ℂ), IsUnit a.det → ∀ φ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ∃ ψ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ⇑ψ = fun u => c * φ (Matrix.of u * a) := by sorry

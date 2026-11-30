-- Prove2me | Theorems.hex_1c.hex_dd.Thm_GlobalTheory_T_lie_algebra_star_closed_bracket
-- name    : GlobalTheory.T.lie_algebra_star_closed_bracket
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:43:08.733218+00:00
-- url     : https://prove2.me/theorems/1cdd9d0b-096a-5891-bd35-4be6cc6e8e4b
-- title:
--   T: lie algebra star closed bracket
-- statement:
--   The T construction uses the lie algebra star closed bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnit
import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_algebra_star_closed_bracket : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}, GlobalTheory.LinRed.IsLinRed G → ∀ 𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), (∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G) → (∀ X ∈ 𝔤, Xᴴ ∈ 𝔤) ∧ ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤 := by sorry

-- Prove2me | Theorems.hex_21.hex_38.Thm_GlobalTheory_CompanionTheory_LieStable_lieAlg_stable
-- name    : GlobalTheory.CompanionTheory.LieStable.lieAlg_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:25:58.855563+00:00
-- url     : https://prove2.me/theorems/2138062f-a313-49a2-b9f7-116d41b77079
-- title:
--   Lie Stable: lie Alg stable
-- statement:
--   The Lie Stable construction uses the lie Alg stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L37-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L37-L59

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_5d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LieStable
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LieStable.lieAlg_stable : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}, GlobalTheory.LinRed.IsLinRed G →
    ∀ 𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      (∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G) →
      (∀ X ∈ 𝔤, Xᴴ ∈ 𝔤) ∧ ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤 := by sorry

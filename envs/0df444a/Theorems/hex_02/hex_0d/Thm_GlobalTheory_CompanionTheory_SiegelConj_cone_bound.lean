-- Prove2me | Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_SiegelConj_cone_bound
-- name    : GlobalTheory.CompanionTheory.SiegelConj.cone_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:54.97155+00:00
-- url     : https://prove2.me/theorems/020db2b2-b8bf-59f0-99df-dcc21fa8041f
-- title:
--   Siegel Conj: cone bound
-- statement:
--   The Siegel Conj construction uses the cone bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L163-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L163-L197

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj

theorem GlobalTheory.CompanionTheory.SiegelConj.cone_bound (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M : ℝ, ∀ s : Fin r → ℝ, (fun i => Real.exp (s i)) ∈ cone r c →
    ∀ α β : Idx r, rk α ≤ rk β → Real.exp (dl s β - dl s α) ≤ M := by sorry

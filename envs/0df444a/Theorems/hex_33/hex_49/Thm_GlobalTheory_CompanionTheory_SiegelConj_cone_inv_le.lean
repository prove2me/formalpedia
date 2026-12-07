-- Prove2me | Theorems.hex_33.hex_49.Thm_GlobalTheory_CompanionTheory_SiegelConj_cone_inv_le
-- name    : GlobalTheory.CompanionTheory.SiegelConj.cone_inv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:36.469636+00:00
-- url     : https://prove2.me/theorems/3349c825-bd2b-5462-84c6-d1f15e6d3acc
-- title:
--   Siegel Conj: cone inv le
-- statement:
--   The Siegel Conj construction uses the cone inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L144-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L144-L161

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

theorem GlobalTheory.CompanionTheory.SiegelConj.cone_inv_le {r : ℕ} {c : ℝ} (hc : 0 < c) {t : Fin r → ℝ} (ht : t ∈ cone r c) (i : Fin r) :
    (t i)⁻¹ ≤ max 1 c⁻¹ ^ r := by sorry

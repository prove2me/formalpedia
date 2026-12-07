-- Prove2me | Theorems.hex_29.hex_01.Thm_GlobalTheory_CompanionTheory_ThetaBound_summable_gauss
-- name    : GlobalTheory.CompanionTheory.ThetaBound.summable_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:58.432185+00:00
-- url     : https://prove2.me/theorems/29014896-9b18-5e2e-a4b8-2edf5a11755f
-- title:
--   Theta Bound: summable gauss
-- statement:
--   The Theta Bound construction uses the summable gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L34-L36

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound

theorem GlobalTheory.CompanionTheory.ThetaBound.summable_gauss {a : ℝ} (ha : 0 < a) :
    Summable fun i : ℕ => Real.exp (-a * ((i : ℝ) + 1) ^ 2) := by sorry

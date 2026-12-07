-- Prove2me | Theorems.hex_12.hex_6c.Thm_GlobalTheory_CompanionTheory_HalfTheta_sqrt_scale
-- name    : GlobalTheory.CompanionTheory.HalfTheta.sqrt_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:40.533955+00:00
-- url     : https://prove2.me/theorems/126c4484-e737-5b86-abde-d32520230f26
-- title:
--   Half Theta: sqrt scale
-- statement:
--   The Half Theta construction uses the sqrt scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L11-L22

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7b.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImPosScaledUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfTheta
open Complex
open scoped Real

theorem GlobalTheory.CompanionTheory.HalfTheta.sqrt_scale {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ≠ 0) :
    ((((m : ℝ) ^ 2 : ℝ) : ℂ) * w) ^ (1 / 2 : ℂ) = (m : ℂ) * w ^ (1 / 2 : ℂ) := by sorry

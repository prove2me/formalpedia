-- Prove2me | Theorems.hex_20.hex_b9.Thm_GlobalTheory_CompanionTheory_HalfIntegral_norm_factor
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.norm_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:46.216574+00:00
-- url     : https://prove2.me/theorems/20b93492-2bfe-595f-83bf-39ec980b4ce4
-- title:
--   Half Integral: norm factor
-- statement:
--   The Half Integral construction uses the norm factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L58-L61

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral

theorem GlobalTheory.CompanionTheory.HalfIntegral.norm_factor (c : ℂ) (hc : c = I ∨ c = -I) (t : ℝ) :
    ‖(1 : ℂ) + c * t‖ = (1 + t ^ 2) ^ (1 / 2 : ℝ) := by sorry

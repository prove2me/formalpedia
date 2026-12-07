-- Prove2me | Theorems.hex_19.hex_d8.Thm_GlobalTheory_CompanionTheory_HalfIntegral_norm_KK_le
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.norm_KK_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:40.912002+00:00
-- url     : https://prove2.me/theorems/19d885fb-3c3e-55e5-a359-850faee3acd1
-- title:
--   Half Integral: norm KK le
-- statement:
--   The Half Integral construction uses the norm KK le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L63-L79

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.norm_KK_le (α β : ℂ) (t : ℝ) :
    ‖KK α β 1 t‖ ≤ (Real.exp (Real.pi * |α.im|) * Real.exp (Real.pi * |β.im|)) *
      (1 + t ^ 2) ^ (-(α + β).re / 2) := by sorry

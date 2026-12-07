-- Prove2me | Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_HalfIntegral_hasDerivAt_factor
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:53.444624+00:00
-- url     : https://prove2.me/theorems/29082ccd-e02a-5705-ae70-b75a7c2941a2
-- title:
--   Half Integral: has Deriv At factor
-- statement:
--   The Half Integral construction uses the has Deriv At factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L19-L28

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_factor (a c : ℂ) (hc : c.re = 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((1 : ℂ) + c * u) ^ (-a))
      (-a * c * ((1 : ℂ) + c * t) ^ (-(a + 1))) t := by sorry

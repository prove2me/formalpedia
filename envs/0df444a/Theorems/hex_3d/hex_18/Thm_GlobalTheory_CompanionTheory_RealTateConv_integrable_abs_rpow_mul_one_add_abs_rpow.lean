-- Prove2me | Theorems.hex_3d.hex_18.Thm_GlobalTheory_CompanionTheory_RealTateConv_integrable_abs_rpow_mul_one_add_abs_rpow
-- name    : GlobalTheory.CompanionTheory.RealTateConv.integrable_abs_rpow_mul_one_add_abs_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:42.231085+00:00
-- url     : https://prove2.me/theorems/3d1854e2-875c-561a-9327-23105516e52a
-- title:
--   Real Tate Conv: integrable abs rpow mul one add abs rpow
-- statement:
--   The Real Tate Conv construction uses the integrable abs rpow mul one add abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightReal.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightReal.lean#L28-L55

import Mathlib
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_7b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv

theorem GlobalTheory.CompanionTheory.RealTateConv.integrable_abs_rpow_mul_one_add_abs_rpow :
    ∀ (r N : ℝ), -1 < r → r + 1 < N →
      MeasureTheory.Integrable (fun x : ℝ => |x| ^ r * (1 + |x|) ^ (-N)) := by sorry

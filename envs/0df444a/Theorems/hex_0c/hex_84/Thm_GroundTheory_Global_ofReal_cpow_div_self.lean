-- Prove2me | Theorems.hex_0c.hex_84.Thm_GroundTheory_Global_ofReal_cpow_div_self
-- name    : GroundTheory.Global.ofReal_cpow_div_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:41:56.683087+00:00
-- url     : https://prove2.me/theorems/0c848b26-ca8e-4068-bf0a-205d33350544
-- title:
--   Global: of Real cpow div self
-- statement:
--   The Global construction uses the of Real cpow div self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Gaussian.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Gaussian.lean#L86-L89

import Mathlib
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex MeasureTheory Set Real
open scoped FourierTransform
noncomputable section

theorem GroundTheory.Global.ofReal_cpow_div_self {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s / (y : ℂ) = (y : ℂ) ^ (s - 1) := by sorry

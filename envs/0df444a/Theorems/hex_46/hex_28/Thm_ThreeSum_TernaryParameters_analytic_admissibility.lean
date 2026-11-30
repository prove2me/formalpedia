-- Prove2me | Theorems.hex_46.hex_28.Thm_ThreeSum_TernaryParameters_analytic_admissibility
-- name    : ThreeSum.TernaryParameters.analytic_admissibility
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:03:28.217067+00:00
-- url     : https://prove2.me/theorems/46289030-5b01-4c9b-ba22-52d7f7c5eb26
-- title:
--   Ternary Parameters: analytic admissibility
-- statement:
--   The Ternary Parameters construction uses the analytic admissibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryParameters.lean#L455-L464
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryParameters.lean#L455-L464

import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_a8.hex_ca.Def_Submission_ThreeSum_TernaryParameters
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem ThreeSum.TernaryParameters.analytic_admissibility :
    0 < bankEntropy ∧ 0 < queryEntropy ∧ partitionEntropy < Hpi ∧
    Halpha < bankEntropy ∧ (Hpi + partitionEntropy) / 2 < Halpha ∧
    0 < Hpi - partitionEntropy + 2 * queryEntropy := by sorry

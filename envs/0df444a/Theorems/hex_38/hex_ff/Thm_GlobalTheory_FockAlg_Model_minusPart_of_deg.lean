-- Prove2me | Theorems.hex_38.hex_ff.Thm_GlobalTheory_FockAlg_Model_minusPart_of_deg
-- name    : GlobalTheory.FockAlg.Model.minusPart_of_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:21:56.839459+00:00
-- url     : https://prove2.me/theorems/38ffc7f8-cac4-53d2-bcba-3f75b74e9b3c
-- title:
--   Model: minus Part of deg
-- statement:
--   The Model construction uses the minus Part of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L38-L44

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.minusPart_of_deg {σ : Type} (A : Module.End ℂ (MvPolynomial σ ℂ)) (P : MvPolynomial σ ℂ)
    (h : P.totalDegree ≤ 1) : minusPart A P = 0 := by sorry

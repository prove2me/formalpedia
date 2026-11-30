-- Prove2me | Theorems.hex_32.hex_46.Thm_GlobalTheory_FockAlg_Model_mem_jointHarm_of_deg
-- name    : GlobalTheory.FockAlg.Model.mem_jointHarm_of_deg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:46.245396+00:00
-- url     : https://prove2.me/theorems/3246cec9-46cb-5977-a8ce-36e63b20308f
-- title:
--   Model: mem joint Harm of deg
-- statement:
--   The Model construction uses the mem joint Harm of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L46-L48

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

theorem GlobalTheory.FockAlg.Model.mem_jointHarm_of_deg {p q r s : ℕ} (P : Pol p q r s) (h : P.totalDegree ≤ 1) :
    P ∈ jointHarm p q r s := by sorry

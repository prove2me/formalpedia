-- Prove2me | Theorems.hex_01.hex_d4.Thm_GlobalTheory_RealGal_QCM_even_finrank_maximalRealSubfield
-- name    : GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:05:45.542336+00:00
-- url     : https://prove2.me/theorems/01d4305a-f1b2-5a73-be72-4933d4caed2b
-- title:
--   QCM: even finrank maximal Real Subfield
-- statement:
--   The QCM construction uses the even finrank maximal Real Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankMaximalRealEven.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankMaximalRealEven.lean#L7-L15

import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_b6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankMaximalRealEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.RealGal

theorem GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω]
    (Q : GlobalTheory.RealGal.QCM E Ω) : Even (Module.finrank ℚ (maximalRealSubfield Q.K)) := by sorry

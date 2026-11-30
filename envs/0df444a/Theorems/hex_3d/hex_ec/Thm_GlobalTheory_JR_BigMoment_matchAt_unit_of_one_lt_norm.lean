-- Prove2me | Theorems.hex_3d.hex_ec.Thm_GlobalTheory_JR_BigMoment_matchAt_unit_of_one_lt_norm
-- name    : GlobalTheory.JR.BigMoment.matchAt_unit_of_one_lt_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:23:34.511826+00:00
-- url     : https://prove2.me/theorems/3decf0a4-864c-4de7-8cf5-804a828aa6fb
-- title:
--   Big Moment: match At unit of one lt norm
-- statement:
--   The Big Moment construction uses the match At unit of one lt norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitIndicatorsMatchAtOfOneLtNormFirstMoment.lean#L31-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitIndicatorsMatchAtOfOneLtNormFirstMoment.lean#L31-L63

import Mathlib
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullToGlIsSelfAdjoint
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitIndicatorsMatchAtOfOneLtNormFirstMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.BigMoment

theorem GlobalTheory.JR.BigMoment.matchAt_unit_of_one_lt_norm :
    ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
      [Unram F E] (r : ℕ) (M : Meas (r + 1) F E) (a : Inv (r + 1) F), 1 < ‖a.2.1 0‖ →
      MatchAt M (unitG (r + 1) F) (unitU (r + 1) F E) a := by sorry

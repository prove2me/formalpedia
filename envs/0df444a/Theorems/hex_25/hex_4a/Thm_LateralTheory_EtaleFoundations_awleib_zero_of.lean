-- Prove2me | Theorems.hex_25.hex_4a.Thm_LateralTheory_EtaleFoundations_awleib_zero_of
-- name    : LateralTheory.EtaleFoundations.awleib_zero_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:46.035468+00:00
-- url     : https://prove2.me/theorems/254a1feb-43be-5b9a-9582-c85172018a78
-- title:
--   Etale Foundations: awleib zero of
-- statement:
--   The Etale Foundations construction uses the awleib zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainDifferentialEvaluationDegreeZero.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainDifferentialEvaluationDegreeZero.lean#L72-L81

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
import Definitions.hex_6c.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleCochainDifferentialEvaluationDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.awleib_zero_of (hd : EtaleCochainDifferentialEvaluationDegreeZero) : EtaleAlexanderWhitneyLeibnizZeroSimplexDegree := by sorry

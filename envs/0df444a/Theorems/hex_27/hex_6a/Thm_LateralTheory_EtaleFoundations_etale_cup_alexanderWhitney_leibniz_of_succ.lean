-- Prove2me | Theorems.hex_27.hex_6a.Thm_LateralTheory_EtaleFoundations_etale_cup_alexanderWhitney_leibniz_of_succ
-- name    : LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_of_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:00.930208+00:00
-- url     : https://prove2.me/theorems/276aa460-c76d-567f-92ea-be50b25586ac
-- title:
--   Etale Foundations: etale cup alexander Whitney leibniz of succ
-- statement:
--   The Etale Foundations construction uses the etale cup alexander Whitney leibniz of succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizOfSucc.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizOfSucc.lean#L28-L29

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_53.hex_53.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero
import Definitions.hex_7c.hex_50.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizOfSucc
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

theorem LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_of_succ (hs : EtaleAlexanderWhitneyLeibnizPositiveSimplexDegree) : EtaleAlexanderWhitneyCupLeibnizRule := by sorry

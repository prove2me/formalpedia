-- Prove2me | Theorems.hex_27.hex_67.Thm_GlobalTheory_LatValSum_norm_le_one_of_isIntegral_int
-- name    : GlobalTheory.LatValSum.norm_le_one_of_isIntegral_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:28.220377+00:00
-- url     : https://prove2.me/theorems/27679bc3-384b-57f4-9951-5b32d1988b2a
-- title:
--   Lat Val Sum: norm le one of is Integral int
-- statement:
--   The Lat Val Sum construction uses the norm le one of is Integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelve.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelve.lean#L11-L15

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
noncomputable section
open GlobalTheory GlobalTheory.LatValSum

theorem GlobalTheory.LatValSum.norm_le_one_of_isIntegral_int {q : ℕ} [Fact q.Prime] {x : ℂ_[q]} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by sorry

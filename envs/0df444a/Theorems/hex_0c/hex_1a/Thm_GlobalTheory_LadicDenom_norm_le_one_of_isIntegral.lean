-- Prove2me | Theorems.hex_0c.hex_1a.Thm_GlobalTheory_LadicDenom_norm_le_one_of_isIntegral
-- name    : GlobalTheory.LadicDenom.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:48:34.462356+00:00
-- url     : https://prove2.me/theorems/0c1ab210-0e97-5cbb-b82a-6800a2530d03
-- title:
--   Ladic Denom: norm le one of is Integral
-- statement:
--   The Ladic Denom construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L21-L26

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Polynomial IntermediateField
open GlobalTheory GlobalTheory.LadicDenom

theorem GlobalTheory.LadicDenom.norm_le_one_of_isIntegral {C : Type} [NormedField C] [IsUltrametricDist C] {x : C} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by sorry

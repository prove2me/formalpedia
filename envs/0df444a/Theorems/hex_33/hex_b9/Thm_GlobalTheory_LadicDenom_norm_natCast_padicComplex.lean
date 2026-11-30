-- Prove2me | Theorems.hex_33.hex_b9.Thm_GlobalTheory_LadicDenom_norm_natCast_padicComplex
-- name    : GlobalTheory.LadicDenom.norm_natCast_padicComplex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:06:03.389337+00:00
-- url     : https://prove2.me/theorems/33b95b10-bafa-5a80-834c-e1d156fcbf79
-- title:
--   Ladic Denom: norm nat Cast padic Complex
-- statement:
--   The Ladic Denom construction uses the norm nat Cast padic Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L10-L12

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

theorem GlobalTheory.LadicDenom.norm_natCast_padicComplex (l : ℕ) [Fact l.Prime] (n : ℕ) : ‖(n : ℂ_[l])‖ = ‖(n : ℚ_[l])‖ := by sorry

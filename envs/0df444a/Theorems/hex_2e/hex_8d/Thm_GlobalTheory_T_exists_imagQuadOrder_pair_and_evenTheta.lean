-- Prove2me | Theorems.hex_2e.hex_8d.Thm_GlobalTheory_T_exists_imagQuadOrder_pair_and_evenTheta
-- name    : GlobalTheory.T.exists_imagQuadOrder_pair_and_evenTheta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:41:09.099033+00:00
-- url     : https://prove2.me/theorems/2e8d94b7-ce2b-548b-af9a-ad1fffe8e28b
-- title:
--   T: exists imag Quad Order pair and even Theta
-- statement:
--   The T construction uses the exists imag Quad Order pair and even Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenThetaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenThetaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsImagQuadOrderPairAndEvenTheta
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_6d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsImagQuadOrderPairAndEvenThetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_imagQuadOrder_pair_and_evenTheta : ∀ d : ℕ, d.Prime → d % 16 = 7 → (∃ L : PeriodPair, IsOK d L ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = discr d) ∧ ∃ θ : ℂ → ℂ, IsTh d θ := by sorry

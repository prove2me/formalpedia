-- Prove2me | Theorems.hex_0f.hex_4a.Thm_GlobalTheory_ThetaGLLayer_rkSub_eq_bot_of_lt
-- name    : GlobalTheory.ThetaGLLayer.rkSub_eq_bot_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:28:46.139937+00:00
-- url     : https://prove2.me/theorems/0f4a15c5-eeb4-5b4d-ac90-a994686f1587
-- title:
--   Theta GLLayer: rk Sub eq bot of lt
-- statement:
--   The Theta GLLayer construction uses the rk Sub eq bot of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRankSubmoduleChainBounded.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRankSubmoduleChainBounded.lean#L77-L81

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_fa.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotientStatement
import Definitions.hex_2b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRankSubmoduleChainBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ThetaGLLayer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}

theorem GlobalTheory.ThetaGLLayer.rkSub_eq_bot_of_lt {ρ : ℕ} (h : m < ρ) : rkSub k n m ρ = ⊥ := by sorry

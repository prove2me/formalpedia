-- Prove2me | Theorems.hex_43.hex_9a.Thm_GlobalTheory_RadicalOrb_mul_idem_eq
-- name    : GlobalTheory.RadicalOrb.mul_idem_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:29.626867+00:00
-- url     : https://prove2.me/theorems/439a6842-89c8-569d-9fe3-ddea533f4046
-- title:
--   Radical Orb: mul idem eq
-- statement:
--   The Radical Orb construction uses the mul idem eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralGLZeroOfRadicalIntegrals.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralGLZeroOfRadicalIntegrals.lean#L35-L46

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_24.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegralsStatement
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}

theorem GlobalTheory.RadicalOrb.mul_idem_eq {ε M : Matrix (Fin r) (Fin r) k} (hε : ε * ε = ε) (hM : ε * (M - 1) * (1 - ε) = M - 1) :
    M * ε = ε ∧ (1 - ε) * M = 1 - ε := by sorry

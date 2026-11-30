-- Prove2me | Theorems.hex_1b.hex_c6.Thm_GlobalTheory_MomOne_thue_normSq
-- name    : GlobalTheory.MomOne.thue_normSq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:06:14.516184+00:00
-- url     : https://prove2.me/theorems/1bc67c07-065c-48c0-8582-e497bad3376a
-- title:
--   Mom One: thue norm Sq
-- statement:
--   The Mom One construction uses the thue norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSmallInPrimePow.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSmallInPrimePow.lean#L10-L20

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrimeStatement
import Definitions.hex_21.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSmallInPrimePow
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
open GlobalTheory GlobalTheory.MomOne

theorem GlobalTheory.MomOne.thue_normSq (d e : ℕ) (he : d + 1 = 4 * e) (u v : ℤ) :
    Complex.normSq ((u : ℂ) + (v : ℂ) * wK d) = ((u ^ 2 + u * v + e * v ^ 2 : ℤ) : ℝ) := by sorry

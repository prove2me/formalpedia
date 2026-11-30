-- Prove2me | Theorems.hex_3c.hex_3b.Thm_GlobalTheory_OtherLoss_wPl_bounds
-- name    : GlobalTheory.OtherLoss.wPl_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:46.249085+00:00
-- url     : https://prove2.me/theorems/3c3be4f8-f94d-4c75-856f-112c6e51a0bb
-- title:
--   Other Loss: w Pl bounds
-- statement:
--   The Other Loss construction uses the w Pl bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OtherLossSum.lean#L115-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OtherLossSum.lean#L115-L147

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G

theorem GlobalTheory.OtherLoss.wPl_bounds {D : D7} {L : SizeData₂ D} (h : SizesAt L) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (z : Bool × HH D) :
    0 ≤ wPl D j z ∧ wPl D j z ≤ 9 * L.sc.b ∧ (z.1 = false → wPl D j z ≤ 3 * (L.sc.b' + L.etaSz)) := by sorry

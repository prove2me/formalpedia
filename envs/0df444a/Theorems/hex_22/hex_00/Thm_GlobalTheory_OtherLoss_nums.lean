-- Prove2me | Theorems.hex_22.hex_00.Thm_GlobalTheory_OtherLoss_nums
-- name    : GlobalTheory.OtherLoss.nums
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:07.102729+00:00
-- url     : https://prove2.me/theorems/22002831-7d4a-56a1-809b-c6e22608145b
-- title:
--   Other Loss: nums
-- statement:
--   The Other Loss construction uses the nums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OtherLossSum.lean#L20-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OtherLossSum.lean#L20-L113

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

theorem GlobalTheory.OtherLoss.nums {D : D7} {L : SizeData₂ D} (h : SizesAt L) :
    (D.R.k : ℝ) * (L.sc.b' + L.etaSz) ≤ D.R.m * L.sc.b ∧ L.Sc ≤ L.sc.b ∧ L.sc.b' ≤ L.sc.b ∧
    L.sc.X'' D.R.n * L.etaSz ≤ L.sc.b ∧ Nm D ^ 2 ≤ L.etaSz ∧ 4 * Nm D ≤ L.etaSz ∧ L.sc.L ≤ L.etaSz ∧
    (D.R.f : ℝ) * L.etaSz ≤ L.sc.b ∧ 2 * L.sc.x ≤ L.sc.b ∧ (∀ t, (L.bT t : ℝ) ≤ 2 * L.sc.b') ∧
    L.sc.w'' D.R.n ≤ L.sc.b' ∧ 0 < L.sc.w'' D.R.n := by sorry

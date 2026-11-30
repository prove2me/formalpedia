-- Prove2me | Theorems.hex_1f.hex_21.Thm_P2M_GlobalTheory_RamifiedLoss_k_b__le_fc9d3cb7cba1
-- name    : P2M_GlobalTheory_RamifiedLoss_k_b__le_fc9d3cb7cba1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:10:03.354284+00:00
-- url     : https://prove2.me/theorems/1f216015-14ed-5cc4-844d-3334768c5dd8
-- title:
--   P2 M Global Theory Ramified Loss k b  le fc9d3cb7cba1: P2 M Global Theory Ramified Loss k b  le fc9d3cb7cba1
-- statement:
--   The P2 M Global Theory Ramified Loss k b  le fc9d3cb7cba1 construction uses the P2 M Global Theory Ramified Loss k b  le fc9d3cb7cba1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L62-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedTau1NeRamifiedTau2.lean#L62-L88

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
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
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}

theorem P2M_GlobalTheory_RamifiedLoss_k_b__le_fc9d3cb7cba1 (h : SizeLstar L) : (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b := by sorry

alias «GlobalTheory».«RamifiedLoss».«k_b'_le» := P2M_GlobalTheory_RamifiedLoss_k_b__le_fc9d3cb7cba1

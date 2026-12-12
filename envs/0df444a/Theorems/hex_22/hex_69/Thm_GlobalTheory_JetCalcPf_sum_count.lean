-- Prove2me | Theorems.hex_22.hex_69.Thm_GlobalTheory_JetCalcPf_sum_count
-- name    : GlobalTheory.JetCalcPf.sum_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:11:04.61968+00:00
-- url     : https://prove2.me/theorems/2269aa48-1c66-5c69-9fab-0935ac884849
-- title:
--   Jet Calc Pf: sum count
-- statement:
--   The Jet Calc Pf construction uses the sum count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCalculusStatement.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCalculusStatement.lean#L56-L61

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_96.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqFactorialSmulStatement
import Definitions.hex_4d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqZeroOfLongStatement
import Definitions.hex_ce.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMultisetWordsMulFactorialStatement
import Definitions.hex_e7.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingReprMulPowerSeriesStatement
import Definitions.hex_e4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCalculusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical
open GlobalTheory GlobalTheory.JetCalcPf
variable {I : Type} [Fintype I] {n : ℕ}

theorem GlobalTheory.JetCalcPf.sum_count (l : List I) : ∑ i, l.count i = l.length := by sorry

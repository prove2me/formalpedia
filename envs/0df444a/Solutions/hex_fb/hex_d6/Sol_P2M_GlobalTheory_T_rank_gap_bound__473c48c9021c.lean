-- Prove2me | solution 1 for P2M_GlobalTheory_T_rank_gap_bound__473c48c9021c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:18:32.066537+00:00
-- url     : https://prove2.me/submissions/54f158d9-4caf-4043-8515-5100cdf1a90a

import Mathlib
import Definitions.hex_c0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsFifthEstimate
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_45.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsFifthEstimateStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b3.hex_b3.Thm_GlobalTheory_BigTop_Fun_ramified_sums_fifth_bound
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RankGapBound := by
  first | exact @GlobalTheory.BigTop.Fun.ramified_sums_fifth_bound | exact GlobalTheory.BigTop.Fun.ramified_sums_fifth_bound | (intros; apply GlobalTheory.BigTop.Fun.ramified_sums_fifth_bound <;> assumption)
end _root_.GlobalTheory.T

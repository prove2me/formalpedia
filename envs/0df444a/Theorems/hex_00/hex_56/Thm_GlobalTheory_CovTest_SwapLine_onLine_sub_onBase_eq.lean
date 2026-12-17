-- Prove2me | Theorems.hex_00.hex_56.Thm_GlobalTheory_CovTest_SwapLine_onLine_sub_onBase_eq
-- name    : GlobalTheory.CovTest.SwapLine.onLine_sub_onBase_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:01:34.470172+00:00
-- url     : https://prove2.me/theorems/00565169-8ebc-59ec-b1db-90ba8c572ee5
-- title:
--   Swap Line: on Line sub on Base eq
-- statement:
--   The Swap Line construction uses the on Line sub on Base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapRAevalIsHomogeneousFiveVars.lean#L163-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapRAevalIsHomogeneousFiveVars.lean#L163-L174

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine

theorem GlobalTheory.CovTest.SwapLine.onLine_sub_onBase_eq (d : ℕ) (a b : ℤ) :
    onLine d a b - onBase d a b = -((X 4 - X 0) * (X 3 - X 0)) * swapP d a b := by sorry

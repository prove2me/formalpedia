-- Prove2me | Theorems.hex_2f.hex_d2.Thm_GlobalTheory_CxForm_RealPull_bas_mul_of_not_disjoint
-- name    : GlobalTheory.CxForm.RealPull.bas_mul_of_not_disjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:19:18.1006+00:00
-- url     : https://prove2.me/theorems/2fd24b15-362a-5b11-b32c-02c6f595e1c2
-- title:
--   Real Pull: bas mul of not disjoint
-- statement:
--   The Real Pull construction uses the bas mul of not disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L33-L35

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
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
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}

theorem GlobalTheory.CxForm.RealPull.bas_mul_of_not_disjoint {S T : Finset (Fin (n + n))} (h : ¬ Disjoint S T) : bas n S * bas n T = 0 := by sorry

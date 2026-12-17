-- Prove2me | Theorems.hex_3d.hex_37.Thm_GlobalTheory_CxForm_PullDelClosed_sum_symm_dz
-- name    : GlobalTheory.CxForm.PullDelClosed.sum_symm_dz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:48:50.073086+00:00
-- url     : https://prove2.me/theorems/3d370c5c-9002-51fc-a241-2edf7ab1ca5b
-- title:
--   Pull Del Closed: sum symm dz
-- statement:
--   The Pull Del Closed construction uses the sum symm dz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorDbarOperatorPullbackConstantFormHolom.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorDbarOperatorPullbackConstantFormHolom.lean#L48-L51

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
import Definitions.hex_57.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullDelClosed
open GlobalTheory.CxForm.FormMul GlobalTheory.CxForm.PullClosed
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullDelClosed.sum_symm_dz {s : Fin n → Fin n → ℂ} (hs : ∀ a c, s a c = s c a) :
    ∑ a, ∑ c, s a c • (dz a * dz c : Alt n) = 0 := by sorry

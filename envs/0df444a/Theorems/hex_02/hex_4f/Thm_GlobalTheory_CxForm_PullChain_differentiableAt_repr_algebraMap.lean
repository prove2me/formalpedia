-- Prove2me | Theorems.hex_02.hex_4f.Thm_GlobalTheory_CxForm_PullChain_differentiableAt_repr_algebraMap
-- name    : GlobalTheory.CxForm.PullChain.differentiableAt_repr_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:51:15.493487+00:00
-- url     : https://prove2.me/theorems/024f4009-0a5c-538b-8c13-3be3e87f5b14
-- title:
--   Pull Chain: differentiable At repr algebra Map
-- statement:
--   The Pull Chain construction uses the differentiable At repr algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarChainRuleHolomorphicPullback.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarChainRuleHolomorphicPullback.lean#L38-L42

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsComplexFormMulStatement
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_f2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommuteStatement
import Definitions.hex_14.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolomStatement
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtingerDerivsCompHolomorphicPullbackDzStatement
import Definitions.hex_52.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReprPullbackComplexFormFderivStatement
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullChain
variable {n : ℕ}

theorem GlobalTheory.CxForm.PullChain.differentiableAt_repr_algebraMap {g : V n → ℂ} {v : V n} (hg : DifferentiableAt ℝ g v)
    (S : Finset (Fin (n + n))) : DifferentiableAt ℝ (fun x => (bas n).repr (algebraMap ℂ (Alt n) (g x)) S) v := by sorry

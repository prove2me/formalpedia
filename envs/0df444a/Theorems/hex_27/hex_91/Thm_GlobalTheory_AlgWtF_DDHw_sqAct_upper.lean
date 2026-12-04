-- Prove2me | Theorems.hex_27.hex_91.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_upper
-- name    : GlobalTheory.AlgWtF.DDHw.sqAct_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:46:29.078307+00:00
-- url     : https://prove2.me/theorems/2791e402-ca9f-5850-9bcb-f1da62478125
-- title:
--   DDHw: sq Act upper
-- statement:
--   The DDHw construction uses the sq Act upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L118-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L118-L142

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable (K : Type) [Field K]

theorem GlobalTheory.AlgWtF.DDHw.sqAct_upper (n : ℕ) (mu : DomWeight n) (B : GL (Fin n) K)
    (hB : (B : Matrix (Fin n) (Fin n) K).BlockTriangular id) :
    sqAct K n mu B (extremal K n mu) = (∏ i, (B : Matrix (Fin n) (Fin n) K) i i ^ mu.w i) • extremal K n mu := by sorry

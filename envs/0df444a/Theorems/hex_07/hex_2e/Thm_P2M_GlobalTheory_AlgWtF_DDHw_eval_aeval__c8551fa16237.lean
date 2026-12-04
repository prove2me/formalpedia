-- Prove2me | Theorems.hex_07.hex_2e.Thm_P2M_GlobalTheory_AlgWtF_DDHw_eval_aeval__c8551fa16237
-- name    : P2M_GlobalTheory_AlgWtF_DDHw_eval_aeval__c8551fa16237
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:33.141383+00:00
-- url     : https://prove2.me/theorems/072ecced-4a66-5ca0-981b-037e7c7071c7
-- title:
--   P2 M Global Theory Alg Wt F DDHw eval aeval  c8551fa16237: P2 M Global Theory Alg Wt F DDHw eval aeval  c8551fa16237
-- statement:
--   The P2 M Global Theory Alg Wt F DDHw eval aeval  c8551fa16237 construction uses the P2 M Global Theory Alg Wt F DDHw eval aeval  c8551fa16237 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L196-L201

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
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]

theorem P2M_GlobalTheory_AlgWtF_DDHw_eval_aeval__c8551fa16237 {σ ρ : Type} (f : σ → MvPolynomial ρ K) (d : ρ → K) (P : MvPolynomial σ K) :
    eval d (aeval f P) = eval (fun x => eval d (f x)) P := by sorry

alias «GlobalTheory».«AlgWtF».«DDHw».«eval_aeval'» := P2M_GlobalTheory_AlgWtF_DDHw_eval_aeval__c8551fa16237

-- Prove2me | Theorems.hex_12.hex_b9.Thm_GlobalTheory_CCRFock_atPl_linear
-- name    : GlobalTheory.CCRFock.atPl_linear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:14:00.473478+00:00
-- url     : https://prove2.me/theorems/12b98750-3a3e-5a79-8ea0-7d0cfe5e4ad8
-- title:
--   CCRFock: at Pl linear
-- statement:
--   The CCRFock construction uses the at Pl linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockMapOfCanonicalCommutationRelations.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockMapOfCanonicalCommutationRelations.lean#L43-L47

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingOperatorsPolynomialEvalPderivStatement
import Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfMapPderivEqAndMapOneNeZeroStatement
import Definitions.hex_34.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesInjectiveStatement
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesCompMulLeftXStatement
import Definitions.hex_31.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesCompPderivStatement
import Definitions.hex_23.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCreationOperatorsCommuteOfCcrStatement
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergAnnihilationCreationCommutatorEqDeltaStatement
import Definitions.hex_f8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFamilyExpandCreationAnnihilationStatement
import Definitions.hex_53.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsEqSumMulLeftPderivStatement
import Definitions.hex_02.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapOfCanonicalCommutationRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.atPl_linear {W Λ : Type} [Fintype W] [DecidableEq W] (w : W) :
    ∃ L : Module.End ℂ (MvPolynomial Λ ℂ) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : W, MvPolynomial Λ ℂ),
      ∀ A, L A = GlobalTheory.RealLift.atPl (V := fun _ : W => MvPolynomial Λ ℂ) w A := by sorry

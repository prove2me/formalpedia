-- Prove2me | Theorems.hex_2e.hex_f4.Thm_GlobalTheory_PolKer_tprod_ne_zero_of_ne
-- name    : GlobalTheory.PolKer.tprod_ne_zero_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:33:45.386382+00:00
-- url     : https://prove2.me/theorems/2ef4b599-9bff-5204-8b62-96c36797ebf6
-- title:
--   Pol Ker: tprod ne zero of ne
-- statement:
--   The Pol Ker construction uses the tprod ne zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAlgebraicDatumNotMatchedZero.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAlgebraicDatumNotMatchedZero.lean#L21-L26

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ff.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolMatchLinear
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumPureMemAlgD
import Definitions.hex_ec.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulSumEqZeroOfPureTensorFunctionZeroStatement
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicDatumNotMatchedZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolKer
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.PolKer.tprod_ne_zero_of_ne {κ : Type} [Fintype κ] {V : κ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {v : ∀ j, V j} (hv : ∀ j, v j ≠ 0) : PiTensorProduct.tprod ℂ v ≠ 0 := by sorry

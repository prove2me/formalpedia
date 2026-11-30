-- Prove2me | Theorems.hex_04.hex_a7.Thm_GlobalTheory_AnPer_SliceTaylor_analyticAt_slice
-- name    : GlobalTheory.AnPer.SliceTaylor.analyticAt_slice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:08:55.063248+00:00
-- url     : https://prove2.me/theorems/04a7889c-4833-5c81-81ff-70af81934fc3
-- title:
--   Slice Taylor: analytic At slice
-- statement:
--   The Slice Taylor construction uses the analytic At slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSliceTaylorAlgHom.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSliceTaylorAlgHom.lean#L38-L43

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_2d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalPropertiesStatement
import Definitions.hex_0b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZeroStatement
import Definitions.hex_32.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticAtIteratedFDerivSliceAndFderivStatement
import Definitions.hex_17.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHolomorphicExtOfValuesStatement
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceTaylorAlgHom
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
open Filter Topology TopologicalSpace GlobalTheory.AnPer TensorProduct
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.SliceTaylor
variable {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}

theorem GlobalTheory.AnPer.SliceTaylor.analyticAt_slice {W : Opens ((I → ℂ) × (Fin g → ℂ))} (h : Hol W) {w : Fin g → ℂ}
    (hw : ((0 : I → ℂ), w) ∈ W) :
    AnalyticAt ℂ (fun x : I ⊕ Fin g → ℂ ↦
      h.fn ((fun i ↦ x (Sum.inl i)), w + fun b ↦ x (Sum.inr b))) 0 := by sorry

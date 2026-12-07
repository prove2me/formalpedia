-- Prove2me | Theorems.hex_33.hex_97.Thm_GlobalTheory_LieFock_quad_basis
-- name    : GlobalTheory.LieFock.quad_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:42.593386+00:00
-- url     : https://prove2.me/theorems/3397979a-1442-50be-852a-465a1b9aa4de
-- title:
--   Lie Fock: quad basis
-- statement:
--   The Lie Fock construction uses the quad basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L61-L89

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped Real ComplexConjugate

theorem GlobalTheory.LieFock.quad_basis {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (x : (ι → ℂ) →ₗ[ℂ] A)
    (y : (ι → ℂ) →ₛₗ[starRingEnd ℂ] A) (c : ℂ) {U Δ X X' : Matrix ι ι ℂ} (h : X * U = U * X') :
    ∑ k, ∑ l, X k l • (x (Pi.single k 1) * c • y ((U * Δ * Uᴴ) *ᵥ Pi.single l 1)) =
      ∑ k, ∑ l, X' k l • (x (U *ᵥ Pi.single k 1) * c • y ((U * Δ) *ᵥ Pi.single l 1)) := by sorry

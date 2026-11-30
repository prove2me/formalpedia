-- Prove2me | Theorems.hex_3b.hex_0a.Thm_GlobalTheory_OneFunctional_FockTensor_fockOne_apply
-- name    : GlobalTheory.OneFunctional.FockTensor.fockOne_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:25.625467+00:00
-- url     : https://prove2.me/theorems/3b0a7285-213d-5ba2-9ef5-f0a6b7d017af
-- title:
--   Fock Tensor: fock One apply
-- statement:
--   The Fock Tensor construction uses the fock One apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L25-L27

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquiv
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum Kronecker Matrix
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.FockTensor

theorem GlobalTheory.OneFunctional.FockTensor.fockOne_apply (a b : ℕ) (α β : ℤ) (h : U a) (g : U b) (f : MvPolynomial (Fin b × Fin a) ℂ) :
    fockOne a b α β (h, g) f =
      ((detU a h ^ α * detU b g ^ β : ℂˣ) : ℂ) • Formalism.GradedWeylDivisibility.sub (g.1 ⊗ₖ (star h.1)ᵀ)ᵀ f := by sorry

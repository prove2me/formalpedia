-- Prove2me | Theorems.hex_12.hex_6f.Thm_P2M_GlobalTheory_OneFunctional_FockTensor_outer__fockOne_iso_ca26111e9890
-- name    : P2M_GlobalTheory_OneFunctional_FockTensor_outer__fockOne_iso_ca26111e9890
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:51.717275+00:00
-- url     : https://prove2.me/theorems/126f91c8-a4ff-56bf-8264-1f74dbdc8227
-- title:
--   P2 M Global Theory One Functional Fock Tensor outer  fock One iso ca26111e9890: P2 M Global Theory One Functional Fock Tensor outer  fock One iso ca26111e9890
-- statement:
--   The P2 M Global Theory One Functional Fock Tensor outer  fock One iso ca26111e9890 construction uses the P2 M Global Theory One Functional Fock Tensor outer  fock One iso ca26111e9890 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L35-L50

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

theorem P2M_GlobalTheory_OneFunctional_FockTensor_outer__fockOne_iso_ca26111e9890 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (α β : ι → ℤ),
    Iso (outer₂ fun τ => fockOne a b (α τ) (β τ)) (fock a b α β) := by sorry

alias «GlobalTheory».«OneFunctional».«FockTensor».«outer₂_fockOne_iso» := P2M_GlobalTheory_OneFunctional_FockTensor_outer__fockOne_iso_ca26111e9890

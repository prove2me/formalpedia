-- Prove2me | Theorems.hex_2c.hex_b8.Thm_GlobalTheory_rTensor_reduction_ne_zero_of_form_eq_one
-- name    : GlobalTheory.rTensor_reduction_ne_zero_of_form_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:56.194037+00:00
-- url     : https://prove2.me/theorems/2cb81cd3-459c-5b38-abd6-88ee539d98f3
-- title:
--   Global Theory: r Tensor reduction ne zero of form eq one
-- statement:
--   The Global Theory construction uses the r Tensor reduction ne zero of form eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RTensorResidueNonzeroOfSplit.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RTensorResidueNonzeroOfSplit.lean#L8-L40

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_0c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory

theorem GlobalTheory.rTensor_reduction_ne_zero_of_form_eq_one :
    ∀ {O R k : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Field k] [Module.Free ℤ O] [Module.Finite ℤ O]
    (ρ₀ : R →+* k), (∀ x, ρ₀ x = 0 → x ∈ IsLocalRing.maximalIdeal R) → ∀ (e : R ⊗[ℤ] O)
    (f : R ⊗[ℤ] O →ₗ[R] R), f e = 1 → ρ₀.toIntAlgHom.toLinearMap.rTensor O e ≠ 0 := by sorry

-- Prove2me | Theorems.hex_47.hex_c0.Thm_GlobalTheory_SkNoFactor_exists_unit_conj_baseChange
-- name    : GlobalTheory.SkNoFactor.exists_unit_conj_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:55.81044+00:00
-- url     : https://prove2.me/theorems/47c09fdc-5952-551a-a9ec-e65e547d4ed8
-- title:
--   Sk No Factor: exists unit conj base Change
-- statement:
--   The Sk No Factor construction uses the exists unit conj base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L46-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L46-L107

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_c2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwiseStatement
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.SkNoFactor

theorem GlobalTheory.SkNoFactor.exists_unit_conj_baseChange : ∀ (S F B : Type) [Field S] [CharZero S] [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] [Ring B]
    [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [Algebra.IsCentral F B] [IsSimpleRing B]
    [FiniteDimensional F B] (n : ℕ), Module.finrank F B = n ^ 2 → ∀ (x₀ : B) (x : S ⊗[ℚ] B),
    (minpoly F x₀).Separable → (minpoly F x₀).natDegree = n →
    (∑ i ∈ Finset.range (n + 1), ((1 : S) ⊗ₜ[ℚ] algebraMap F B ((minpoly F x₀).coeff i)) * x ^ i = 0) →
    (∀ c : Fin n → S ⊗[ℚ] F, ∑ j, Algebra.TensorProduct.map (AlgHom.id S S) (IsScalarTower.toAlgHom ℚ F B) (c j) *
      x ^ (j : ℕ) = 0 → c = 0) →
    ∃ g : (S ⊗[ℚ] B)ˣ, (g : S ⊗[ℚ] B) * ((1 : S) ⊗ₜ[ℚ] x₀) = x * g := by sorry

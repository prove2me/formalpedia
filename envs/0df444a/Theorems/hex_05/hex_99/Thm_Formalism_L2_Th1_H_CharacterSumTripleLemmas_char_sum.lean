-- Prove2me | Theorems.hex_05.hex_99.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_char_sum
-- name    : Formalism.L2.Th1.H.CharacterSumTripleLemmas.char_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:22:32.191061+00:00
-- url     : https://prove2.me/theorems/05990468-3b86-4889-99be-ed574f9a7314
-- title:
--   Character Sum Triple Lemmas: char sum
-- statement:
--   The Character Sum Triple Lemmas construction uses the char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L61-L104

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.CharacterSumTripleLemmas.char_sum {H : Sesq V} (hH : IsHerm H) {M Λ : AddSubgroup V} (hΛ : IsSelfDual H Λ)
    {R : Finset V} (hR : IsReps M Λ R) {v : V}
    (hv : ∀ t ∈ Λ, t ∈ M → ∃ m : ℤ, altE H t v = (m : ℝ)) [Decidable (v ∈ Λ)] :
    ∑ x ∈ R, Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x v : ℂ))
      = if v ∈ Λ then (R.card : ℂ) else 0 := by sorry

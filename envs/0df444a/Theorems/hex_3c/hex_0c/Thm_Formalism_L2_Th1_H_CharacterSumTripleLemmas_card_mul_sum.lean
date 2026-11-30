-- Prove2me | Theorems.hex_3c.hex_0c.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_card_mul_sum
-- name    : Formalism.L2.Th1.H.CharacterSumTripleLemmas.card_mul_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:57.315938+00:00
-- url     : https://prove2.me/theorems/3c0cbacb-b85b-40c8-bcde-54888dd8b340
-- title:
--   Character Sum Triple Lemmas: card mul sum
-- statement:
--   The Character Sum Triple Lemmas construction uses the card mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L44-L59

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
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

theorem Formalism.L2.Th1.H.CharacterSumTripleLemmas.card_mul_sum {M' M Λ : AddSubgroup V} {R S : Finset V} (hR : IsReps M' Λ R)
    (hS : IsReps M Λ S) (hM : M' ≤ M) (T : V → ℂ)
    (hT : ∀ x ∈ Λ, ∀ t ∈ Λ, t ∈ M → T (x + t) = T x) :
    (S.card : ℂ) * ∑ x ∈ R, T x = (R.card : ℂ) * ∑ x ∈ S, T x := by sorry

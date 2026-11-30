-- Prove2me | Theorems.hex_10.hex_10.Thm_Formalism_MainNotions_G_GLWeightTheory_monomial_mul_prod_binomial_term
-- name    : Formalism.MainNotions.G.GLWeightTheory.monomial_mul_prod_binomial_term
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T09:55:30.194249+00:00
-- url     : https://prove2.me/theorems/1010a4b3-fb44-41e5-9fc6-e6fe1acecadc
-- title:
--   GLWeight Theory: monomial mul prod binomial term
-- statement:
--   The GLWeight Theory construction uses the monomial mul prod binomial term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MatrixSubstTransvectionMonomialOfFixed.lean#L117-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MatrixSubstTransvectionMonomialOfFixed.lean#L117-L159

import Definitions.hex_a2.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MatrixSubstTransvectionX
import Definitions.hex_cd.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MatrixSubstTransvectionMonomialOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G
variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
  (a b : Fin n) (t : B) (m : ι × Fin n →₀ ℕ)
variable {R : Type*} [CommRing R] (φ : R →+* B)

theorem Formalism.MainNotions.G.GLWeightTheory.monomial_mul_prod_binomial_term (p : ι → ℕ) (hp : ∀ l, p l ≤ sourceExp LL S a b m l) :
    monomial (m - sourceVariableExponent LL S a b m) (1 : B) *
      ∏ l : ι, ((C (letterSign B LL l * t) * X (targetVar LL a b l)) ^ (p l) *
        X (sourceVar LL a b l) ^ (sourceExp LL S a b m l - p l) * (((sourceExp LL S a b m l).choose (p l) : ℕ) :
          MvPolynomial (ι × Fin n) B)) =
      C (t ^ (∑ l, p l)) * monomial (shiftedExponent LL a b m p) (rootShiftCoefficient B LL a b m p) := by sorry

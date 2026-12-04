-- Prove2me | Theorems.hex_3c.hex_56.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_lieActionCusp_eq_smul
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.exists_lieActionCusp_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:42.781476+00:00
-- url     : https://prove2.me/theorems/3c561133-5d78-5a49-8327-ce9fd40f9043
-- title:
--   Unitary Admissible: exists lie Action Cusp eq smul
-- statement:
--   The Unitary Admissible construction uses the exists lie Action Cusp eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L147-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L147-L161

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)

theorem GroundTheory.Automorphic.UnitaryAdmissible.exists_lieActionCusp_eq_smul (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible)
    (Z₀ : (isExpLieAlgebra K n).lieSubalgebra)
    (hZ : ∀ X : (isExpLieAlgebra K n).lieSubalgebra, ⁅Z₀, X⁆ = 0)
    (hAd : ∀ g : archGroup K n, (isExpLieAlgebra K n).Ad g ((isExpLieAlgebra K n).ofLie Z₀) =
      (isExpLieAlgebra K n).ofLie Z₀) :
    ∃ c : ℂ, ∀ φ ∈ U, lieActionCusp K n Z₀ φ = c • φ := by sorry

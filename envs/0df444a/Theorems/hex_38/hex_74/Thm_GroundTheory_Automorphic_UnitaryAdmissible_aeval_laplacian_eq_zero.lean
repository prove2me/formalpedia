-- Prove2me | Theorems.hex_38.hex_74.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_laplacian_eq_zero
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.aeval_laplacian_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:08.267988+00:00
-- url     : https://prove2.me/theorems/38744d13-c1c6-50da-9660-52a75919a435
-- title:
--   Unitary Admissible: aeval laplacian eq zero
-- statement:
--   The Unitary Admissible construction uses the aeval laplacian eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L193-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L193-L237

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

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

theorem GroundTheory.Automorphic.UnitaryAdmissible.aeval_laplacian_eq_zero {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra) (ε : Fin d → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (ω : ℂ) (hω : ∀ φ ∈ U, uActionCusp K n (casimir b ε) φ = ω • φ) (q : Polynomial ℂ) {φ : U}
    (hq : Polynomial.aeval (∑ i, (cuspSubmodule K n U hρ hσ hτ).gk.ρ (lapZ b ε i) *
      (cuspSubmodule K n U hρ hσ hτ).gk.ρ (lapZ b ε i)) q φ = 0) :
    Polynomial.aeval (uActionCusp K n (laplacianU K n b)) (q.comp (Polynomial.X - Polynomial.C ω))
      (φ : cuspForms K n) = 0 := by sorry

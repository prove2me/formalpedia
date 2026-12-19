-- Prove2me | Theorems.hex_28.hex_e9.Thm_GroundTheory_Automorphic_UnitaryAdmissible_isAdmissible_cuspSubmodule
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.isAdmissible_cuspSubmodule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:11:23.459049+00:00
-- url     : https://prove2.me/theorems/28e95daa-f759-522e-9bb1-c1cad2de7596
-- title:
--   Unitary Admissible: is Admissible cusp Submodule
-- statement:
--   The Unitary Admissible construction uses the is Admissible cusp Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible.lean#L23-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible.lean#L23-L101

import Mathlib
import Definitions.hex_b1.hex_c6.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_FiltrationCocycleLiftCriterion
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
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
open AutomorphicForm Module Set GKTensor CompactRep
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.UnitaryAdmissible.isAdmissible_cuspSubmodule (U : Submodule ℂ (cuspForms K n))
    (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
    (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
    (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible) :
    (cuspSubmodule K n U hρ hσ hτ).IsAdmissible := by sorry

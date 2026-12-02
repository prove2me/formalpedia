-- Prove2me | Theorems.hex_47.hex_4e.Thm_UpperTheory_exists_h1Mu_of_locally_unit_times_power
-- name    : UpperTheory.exists_h1Mu_of_locally_unit_times_power
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:50.020156+00:00
-- url     : https://prove2.me/theorems/474e5418-fc77-5d5a-b782-e1d89fe90be2
-- title:
--   Upper Theory: exists h1 Mu of locally unit times power
-- statement:
--   The Upper Theory construction uses the exists h1 Mu of locally unit times power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsH1MuOfLocallyUnitTimesPower.lean#L235-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsH1MuOfLocallyUnitTimesPower.lean#L235-L249

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuGlueOfCompatible
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_9d.hex_01.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuOfLocallyUnitTimesPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.exists_h1Mu_of_locally_unit_times_power :
    ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) [IsIntegral X], Nonempty (Prim q Γ(X, ⊤)) → IsUnit (q : Γ(X, ⊤)) → CompactSpace X → (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) → ∀ F : (X.functionField)ˣ, (∀ y : X, ∃ (u : (X.presheaf.stalk y)ˣ) (h : (X.functionField)ˣ), (F : X.functionField) = algebraMap (X.presheaf.stalk y) X.functionField u * (h : X.functionField) ^ q) → ∃ x : Ht q (sch.obj X) 1 1, pl q 1 (X.fromSpecStalk (genericPoint X)) 1 x = kum q (X := Spec X.functionField) (Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom F) := by sorry

-- Prove2me | Theorems.hex_1b.hex_b9.Thm_UpperTheory_subsingleton_cohomologyClass_of_bounded_of_cycles_lift
-- name    : UpperTheory.subsingleton_cohomologyClass_of_bounded_of_cycles_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:28.372758+00:00
-- url     : https://prove2.me/theorems/1bb9c5e1-2cd7-578f-bbde-f591f2db7693
-- title:
--   Upper Theory: subsingleton cohomology Class of bounded of cycles lift
-- statement:
--   The Upper Theory construction uses the subsingleton cohomology Class of bounded of cycles lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonCohomologyClassOfBoundedOfCyclesLift.lean#L34-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonCohomologyClassOfBoundedOfCyclesLift.lean#L34-L68

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_61.hex_91.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonCohomologyClassOfBoundedOfCyclesLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.subsingleton_cohomologyClass_of_bounded_of_cycles_lift :
    ∀ (K D : Cx ℤ) [K.IsStrictlyLE 0] (a : ℤ) [D.IsStrictlyGE a], (∀ (p j : ℤ) (f : K.X p ⟶ D.X j), f ≫ D.d j (j + 1) = 0 → ∃ g : K.X p ⟶ D.X (j - 1), g ≫ D.d (j - 1) j = f) → ∀ n : ℤ, Subsingleton (CohomologyClass K D n) := by sorry

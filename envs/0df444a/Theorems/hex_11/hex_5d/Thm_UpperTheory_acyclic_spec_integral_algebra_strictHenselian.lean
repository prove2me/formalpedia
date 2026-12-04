-- Prove2me | Theorems.hex_11.hex_5d.Thm_UpperTheory_acyclic_spec_integral_algebra_strictHenselian
-- name    : UpperTheory.acyclic_spec_integral_algebra_strictHenselian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:34.562936+00:00
-- url     : https://prove2.me/theorems/115d603c-4124-5a3c-9fbb-07dc806e3201
-- title:
--   Upper Theory: acyclic spec integral algebra strict Henselian
-- statement:
--   The Upper Theory construction uses the acyclic spec integral algebra strict Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyclicSpecIntegralAlgebraStrictHenselian.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyclicSpecIntegralAlgebraStrictHenselian.lean#L101-L116

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_65.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecFiniteAlgebraStrictHenselian
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
import Definitions.hex_7c.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecIntegralAlgebraStrictHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.acyclic_spec_integral_algebra_strictHenselian :
    ∀ (q : ℕ) (O R : Type) [CommRing O] [CommRing R] [Algebra O R] [Algebra.IsIntegral O R], SH O → IsUnit (q : O) → Acyc q (sp R) := by sorry

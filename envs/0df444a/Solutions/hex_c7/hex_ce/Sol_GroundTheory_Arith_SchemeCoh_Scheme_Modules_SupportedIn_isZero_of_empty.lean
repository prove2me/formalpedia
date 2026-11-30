-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.isZero_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:11.854224+00:00
-- url     : https://prove2.me/submissions/6f012ca2-261f-4f41-8f26-e69a76bacf4d

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Theorems.hex_c3.hex_b5.Thm_GroundTheory_Arith_SchemeCoh_isZero_of_forall_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
namespace GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
theorem _root_.solution {F : X.Modules} (h : Scheme.Modules.SupportedIn F ∅) : IsZero F :=
  isZero_of_forall_eq_zero F fun U s => h U (Set.disjoint_empty _) s
end GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn

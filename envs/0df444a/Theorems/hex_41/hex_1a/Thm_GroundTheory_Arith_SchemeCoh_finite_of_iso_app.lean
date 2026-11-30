-- Prove2me | Theorems.hex_41.hex_1a.Thm_GroundTheory_Arith_SchemeCoh_finite_of_iso_app
-- name    : GroundTheory.Arith.SchemeCoh.finite_of_iso_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:44:20.889507+00:00
-- url     : https://prove2.me/theorems/411a0420-45fe-515a-98cc-a220f729ee8a
-- title:
--   Scheme Coh: finite of iso app
-- statement:
--   The Scheme Coh construction uses the finite of iso app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L146-L156

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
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
universe u
noncomputable section
variable {X Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.finite_of_iso_app {Z : Scheme.{u}} {M N : Z.Modules} (e : M ≅ N) (W : Z.Opens)
    [Module.Finite Γ(Z, W) Γ(M, W)] : Module.Finite Γ(Z, W) Γ(N, W) := by sorry

-- Prove2me | Theorems.hex_2b.hex_ac.Thm_GroundTheory_Arith_SchemeCoh_finite_pullback_of_isAffine
-- name    : GroundTheory.Arith.SchemeCoh.finite_pullback_of_isAffine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:44:16.356142+00:00
-- url     : https://prove2.me/theorems/2bacc167-f7fd-5c25-876e-a558792fe891
-- title:
--   Scheme Coh: finite pullback of is Affine
-- statement:
--   The Scheme Coh construction uses the finite pullback of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L64-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L64-L91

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
variable {T U : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.finite_pullback_of_isAffine (g : T ⟶ U) [IsAffine T] [IsAffine U] (N : U.Modules)
    [N.IsQuasicoherent] [Module.Finite Γ(U, ⊤) Γ(N, ⊤)] :
    Module.Finite Γ(T, ⊤) Γ((Scheme.Modules.pullback g).obj N, ⊤) := by sorry

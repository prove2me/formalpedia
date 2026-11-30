-- Prove2me | Theorems.hex_3f.hex_65.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_injective
-- name    : GroundTheory.Arith.SchemeCoh.affine_fromSpec_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:49.85352+00:00
-- url     : https://prove2.me/theorems/3f65cb20-39d8-5f2e-9a55-526f922a1c5f
-- title:
--   Scheme Coh: affine from Spec injective
-- statement:
--   The Scheme Coh construction uses the affine from Spec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L180-L181

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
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
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)

theorem GroundTheory.Arith.SchemeCoh.affine_fromSpec_injective : Function.Injective hU.fromSpec := by sorry

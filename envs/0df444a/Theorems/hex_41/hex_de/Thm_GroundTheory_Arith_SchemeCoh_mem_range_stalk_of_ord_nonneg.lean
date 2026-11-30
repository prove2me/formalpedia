-- Prove2me | Theorems.hex_41.hex_de.Thm_GroundTheory_Arith_SchemeCoh_mem_range_stalk_of_ord_nonneg
-- name    : GroundTheory.Arith.SchemeCoh.mem_range_stalk_of_ord_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:07.941899+00:00
-- url     : https://prove2.me/theorems/41de4e89-cdbc-4c10-9211-5779524e84df
-- title:
--   Scheme Coh: mem range stalk of ord nonneg
-- statement:
--   The Scheme Coh construction uses the mem range stalk of ord nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L364-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L364-L418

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
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.mem_range_stalk_of_ord_nonneg (x : X) (f : X.functionField)
    (h : ∀ Z : PrimeDivisor X, Z.point ⤳ x → 0 ≤ Z.ord f) :
    f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by sorry

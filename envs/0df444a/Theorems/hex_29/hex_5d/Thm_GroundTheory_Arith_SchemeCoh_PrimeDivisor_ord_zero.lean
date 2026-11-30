-- Prove2me | Theorems.hex_29.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_zero
-- name    : GroundTheory.Arith.SchemeCoh.PrimeDivisor.ord_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:26.88525+00:00
-- url     : https://prove2.me/theorems/295dda75-45d3-4878-92d1-461c62754559
-- title:
--   Prime Divisor: ord zero
-- statement:
--   The Prime Divisor construction uses the ord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L27-L28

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
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.PrimeDivisor.ord_zero (x : PrimeDivisor X) : x.ord 0 = 0 := by sorry

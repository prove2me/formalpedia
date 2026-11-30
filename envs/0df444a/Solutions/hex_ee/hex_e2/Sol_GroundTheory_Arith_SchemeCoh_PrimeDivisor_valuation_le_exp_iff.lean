-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.PrimeDivisor.valuation_le_exp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:23:55.311999+00:00
-- url     : https://prove2.me/submissions/62363aaf-d86b-4b1a-8cf0-d41bfc6aeec2

import Mathlib
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh
namespace PrimeDivisor
theorem _root_.solution (Z : PrimeDivisor X) {f : X.functionField} (hf : f ≠ 0)
    (n : ℤ) : Z.valuation f ≤ WithZero.exp n ↔ -n ≤ Z.ord f := by
  have hv0 : Z.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  rw [← WithZero.log_le_iff_le_exp hv0, PrimeDivisor.ord]
  omega
end PrimeDivisor
end GroundTheory.Arith.SchemeCoh

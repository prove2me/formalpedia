-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.nonempty_divisorSheaf_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:03.915553+00:00
-- url     : https://prove2.me/submissions/e389effa-e71e-4969-a8df-3268bf29d36a

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Theorems.hex_28.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_exists_principal_of_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D E : WeilDivisor X) :
    Nonempty (divisorSheaf D ≅ divisorSheaf E) ↔ D - E ∈ principalDivisors X := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨c, hc⟩ := exists_principal_of_iso e
    exact ⟨Additive.ofMul c, hc.symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨divisorMulIso (Additive.toMul a) ha.symm⟩
end GroundTheory.Arith.SchemeCoh

-- Prove2me | solution 1 for GroundTheory.Global.isogenyPullback_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:35:54.964141+00:00
-- url     : https://prove2.me/submissions/b4b1a485-9f8a-48f3-97a9-e957dcaf3359

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Theorems.hex_2f.hex_42.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution {φ ψ χ : Isogeny E E'} (h : χ.1 = φ.1 + ψ.1) :
    isogenyPullback χ (invariantDifferential E') =
      isogenyPullback φ (invariantDifferential E') + isogenyPullback ψ (invariantDifferential E') := by
  rw [isogenyPullback_invariantDifferential, isogenyPullback_invariantDifferential,
    isogenyPullback_invariantDifferential, h, omegaAt_add]
end GroundTheory.Global

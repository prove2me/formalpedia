-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.scale_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:16:30.083897+00:00
-- url     : https://prove2.me/submissions/76cc8ce4-cdf4-48a1-b47f-f934ded8bb79

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Theorems.hex_f9.hex_9a.Thm_GroundTheory_Arith_Modular_scale_homog
import Theorems.hex_2a.hex_3d.Thm_P2M_GroundTheory_Arith_Modular_Weierstrass___cubic_a459136b2902

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution {j : Fin 3} : scale (π W) j W.toProjective.polynomial = 0 := by
  have h := scale_homog (π W) j (isHomogeneous_cubic W)
  rw [π_cubic, map_zero] at h
  have hu : algebraMap (HomRing W) (Localization.Away (var W j)) (var W j) * vinv W j = 1 :=
    IsLocalization.Away.mul_invSelf _
  have : scale (π W) j W.toProjective.polynomial =
      scale (π W) j W.toProjective.polynomial *
        algebraMap (HomRing W) (Localization.Away (var W j)) (var W j ^ 3) * vinv W j ^ 3 := by
    rw [map_pow, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  rw [this, h, zero_mul]
end GroundTheory.Arith.Modular.Weierstrass

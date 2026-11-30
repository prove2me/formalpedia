-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.equation_xI_zI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:36:53.97982+00:00
-- url     : https://prove2.me/submissions/b7b89c91-1393-443d-a728-977a608fdbb9

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
open Polynomial Polynomial.Bivariate
open GroundTheory.Arith.Modular.Weierstrass
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution :
    xI W ^ 3 + algebraMap R _ W.a₂ * zI W * xI W ^ 2 +
      (algebraMap R _ W.a₄ * zI W ^ 2 - algebraMap R _ W.a₁ * zI W) * xI W +
        (algebraMap R _ W.a₆ * zI W ^ 3 - algebraMap R _ W.a₃ * zI W ^ 2 - zI W) = 0 := by
  have h : AdjoinRoot.mk (infPolynomial W) (Y ^ 3 + C (C W.a₂ * X) * Y ^ 2 +
      C (C W.a₄ * X ^ 2 - C W.a₁ * X) * Y + C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X)) = 0 :=
    AdjoinRoot.mk_self
  have ha : ∀ a : R, algebraMap R (InfChart W) a = AdjoinRoot.of (infPolynomial W) (C a) :=
    fun a => rfl
  simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [xI, zI, ha]
  linear_combination h
end GroundTheory.Arith.Modular.Weierstrass

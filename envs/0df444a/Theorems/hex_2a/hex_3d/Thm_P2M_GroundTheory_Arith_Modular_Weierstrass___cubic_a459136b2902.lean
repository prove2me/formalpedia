-- Prove2me | Theorems.hex_2a.hex_3d.Thm_P2M_GroundTheory_Arith_Modular_Weierstrass___cubic_a459136b2902
-- name    : P2M_GroundTheory_Arith_Modular_Weierstrass___cubic_a459136b2902
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:05.716993+00:00
-- url     : https://prove2.me/theorems/2a3de29e-0fa6-5896-b597-ba3256f3d0e3
-- title:
--   P2 M Ground Theory Arith Modular Weierstrass   cubic a459136b2902: P2 M Ground Theory Arith Modular Weierstrass   cubic a459136b2902
-- statement:
--   The P2 M Ground Theory Arith Modular Weierstrass   cubic a459136b2902 construction uses the P2 M Ground Theory Arith Modular Weierstrass   cubic a459136b2902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L194-L195

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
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

theorem P2M_GroundTheory_Arith_Modular_Weierstrass___cubic_a459136b2902 : π W W.toProjective.polynomial = 0 := by sorry

alias «GroundTheory».«Arith».«Modular».«Weierstrass».«π_cubic» := P2M_GroundTheory_Arith_Modular_Weierstrass___cubic_a459136b2902

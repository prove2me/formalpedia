-- Prove2me | Theorems.hex_32.hex_ea.Thm_GroundTheory_Arith_Modular_Weierstrass_awayTo_scalarAway
-- name    : GroundTheory.Arith.Modular.Weierstrass.awayTo_scalarAway
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:47:15.070993+00:00
-- url     : https://prove2.me/theorems/32ea56bf-7aea-5a33-b724-75718d7199ac
-- title:
--   Weierstrass: away To scalar Away
-- statement:
--   The Weierstrass construction uses the away To scalar Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L322-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L322-L327

import Mathlib
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Definitions.hex_07.hex_72.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassChartIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Modular.Weierstrass.awayTo_scalarAway {j : Fin 3} {T : Type u} [CommRing T] (ψ : MvPolynomial (Fin 3) R →+* T)
    (hψ1 : ψ (X j) = 1) (hψF : ψ W.toProjective.polynomial = 0) (r : R) :
    awayTo W ψ hψ1 hψF (scalarAway W j r) = ψ (C r) := by sorry

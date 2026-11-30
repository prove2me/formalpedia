-- Prove2me | Theorems.hex_34.hex_fb.Thm_GroundTheory_Arith_Modular_Weierstrass_chartZEquiv_scalarAway
-- name    : GroundTheory.Arith.Modular.Weierstrass.chartZEquiv_scalarAway
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:53.482256+00:00
-- url     : https://prove2.me/theorems/34fbfdf2-f9e0-500f-ac3a-f9f74c30b6fc
-- title:
--   Weierstrass: chart ZEquiv scalar Away
-- statement:
--   The Weierstrass construction uses the chart ZEquiv scalar Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L329-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L329-L331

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

theorem GroundTheory.Arith.Modular.Weierstrass.chartZEquiv_scalarAway (r : R) : chartZEquiv W (scalarAway W 2 r) = algebraMap R _ r := by sorry

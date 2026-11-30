-- Prove2me | Theorems.hex_0c.hex_9c.Thm_GroundTheory_Arith_Modular_Weierstrass_monic_infPolynomial
-- name    : GroundTheory.Arith.Modular.Weierstrass.monic_infPolynomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:56.468002+00:00
-- url     : https://prove2.me/theorems/0c9c5ef7-e8e3-4750-ac03-da456f0719dc
-- title:
--   Weierstrass: monic inf Polynomial
-- statement:
--   The Weierstrass construction uses the monic inf Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L37-L40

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

theorem GroundTheory.Arith.Modular.Weierstrass.monic_infPolynomial : (infPolynomial W).Monic := by sorry

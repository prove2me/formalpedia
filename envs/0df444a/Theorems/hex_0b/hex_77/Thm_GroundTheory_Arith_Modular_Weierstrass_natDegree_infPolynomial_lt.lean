-- Prove2me | Theorems.hex_0b.hex_77.Thm_GroundTheory_Arith_Modular_Weierstrass_natDegree_infPolynomial_lt
-- name    : GroundTheory.Arith.Modular.Weierstrass.natDegree_infPolynomial_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:29.241311+00:00
-- url     : https://prove2.me/theorems/0b77167f-5257-5575-8765-e0efc58b8dd1
-- title:
--   Weierstrass: nat Degree inf Polynomial lt
-- statement:
--   The Weierstrass construction uses the nat Degree inf Polynomial lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L33-L35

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

theorem GroundTheory.Arith.Modular.Weierstrass.natDegree_infPolynomial_lt : (C (C W.a₂ * X) * Y ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * Y +
    C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X) : R[X][Y]).degree < 3 := by sorry

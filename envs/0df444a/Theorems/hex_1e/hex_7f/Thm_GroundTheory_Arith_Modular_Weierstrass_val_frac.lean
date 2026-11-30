-- Prove2me | Theorems.hex_1e.hex_7f.Thm_GroundTheory_Arith_Modular_Weierstrass_val_frac
-- name    : GroundTheory.Arith.Modular.Weierstrass.val_frac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:09:27.685084+00:00
-- url     : https://prove2.me/theorems/1e7fb01a-729c-4af2-80fc-7db21a643a99
-- title:
--   Weierstrass: val frac
-- statement:
--   The Weierstrass construction uses the val frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassProj.lean#L206-L211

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

theorem GroundTheory.Arith.Modular.Weierstrass.val_frac (j k : Fin 3) :
    (frac W j k).val = algebraMap (HomRing W) (Localization.Away (var W j)) (var W k) * vinv W j := by sorry

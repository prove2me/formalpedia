-- Prove2me | Theorems.hex_18.hex_44.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_x_of_normal_form
-- name    : GroundTheory.Arith.Abelian.pi_sq_dvd_x_of_normal_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:15.351257+00:00
-- url     : https://prove2.me/theorems/1844add5-555c-5faf-8219-a203c93ee236
-- title:
--   Abelian: pi sq dvd x of normal form
-- statement:
--   The Abelian construction uses the pi sq dvd x of normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L90-L103

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.pi_sq_dvd_x_of_normal_form (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) (h3 : π ^ 3 ∣ W.a₃) (h4 : π ^ 3 ∣ W.a₄)
    (h6 : π ^ 5 ∣ W.a₆) {x y : 𝒪} (e : W.toAffine.Equation x y) (dx : π ∣ x) (dy : π ∣ y) :
    π ^ 2 ∣ x ∧ π ^ 3 ∣ y := by sorry

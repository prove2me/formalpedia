-- Prove2me | Theorems.hex_0b.hex_92.Thm_GroundTheory_Arith_Abelian_dvd_quad_IV
-- name    : GroundTheory.Arith.Abelian.dvd_quad_IV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:25.468615+00:00
-- url     : https://prove2.me/theorems/0b9283ba-361d-518c-9866-1ae0738091c4
-- title:
--   Abelian: dvd quad IV
-- statement:
--   The Abelian construction uses the dvd quad IV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L58-L69

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.dvd_quad_IV (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π * A₃)
    (h4 : π ^ 2 ∣ W.a₄) (h6 : W.a₆ = π ^ 2 * A₆) {x y Y : 𝒪} (e : W.toAffine.Equation x y)
    (dx : π ∣ x) (hy : y = π * Y) : π ∣ Y ^ 2 + A₃ * Y - A₆ := by sorry

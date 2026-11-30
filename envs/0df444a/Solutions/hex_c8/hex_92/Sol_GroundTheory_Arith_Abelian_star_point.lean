-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.star_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:51:28.564353+00:00
-- url     : https://prove2.me/submissions/151fdeb4-7da6-4472-8c91-30f05e53d181

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_80.hex_be.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_y_of_double_root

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ 2 * A₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : W.a₆ = π ^ 4 * A₆) {x y : 𝒪} (e : W.toAffine.Equation x y)
    (dx : π ∣ x) (dy : π ∣ y) :
    π ^ 2 ∣ x ∧ ∃ Y, y = π ^ 2 * Y ∧ π ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₄, hB₄⟩ := h4
  obtain ⟨X, rfl⟩ := dx
  obtain ⟨hy2, hP⟩ := pi_sq_dvd_y_of_double_root W hπ hA₁ (A₂ := π * B₂) (by rw [hB₂]; ring) h3
    (A₄ := π * B₄) (by rw [hB₄]; ring) (A₆ := π * A₆) (by rw [h6]; ring) e rfl dy
  have hX : π ∣ X := by
    apply hπ.prime.dvd_of_dvd_pow (n := 3)
    obtain ⟨c, hc⟩ := hP
    exact ⟨c - B₂ * X ^ 2 - B₄ * X - A₆, by linear_combination hc⟩
  obtain ⟨X', rfl⟩ := hX
  obtain ⟨Y, rfl⟩ := hy2
  refine ⟨⟨X', by ring⟩, Y, rfl, ?_⟩
  rw [equation_iff, hA₁, hB₂, h3, hB₄, h6] at e
  have hπ4 : π ^ 4 ≠ 0 := pow_ne_zero _ hπ.ne_zero
  exact ⟨π * X' ^ 3 + π * B₂ * X' ^ 2 + B₄ * X' - A₁ * X' * Y,
    mul_left_cancel₀ hπ4 (by linear_combination e)⟩
end GroundTheory.Arith.Abelian

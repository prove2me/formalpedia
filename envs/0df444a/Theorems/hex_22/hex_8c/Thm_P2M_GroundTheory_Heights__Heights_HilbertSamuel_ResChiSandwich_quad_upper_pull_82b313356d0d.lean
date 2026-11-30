-- Prove2me | Theorems.hex_22.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:12:43.940471+00:00
-- url     : https://prove2.me/theorems/228ccac8-b8eb-5584-9f56-ab6a5ff46fba
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich quad upper pull 82b313356d0d: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich quad upper pull 82b313356d0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich quad upper pull 82b313356d0d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich quad upper pull 82b313356d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichUpper.lean#L61-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichUpper.lean#L61-L114

import Mathlib
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m)
    {n k r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ} (hb : IsSecBasis x n b)
    (H : Fin (projDeg x e) → MvPolynomial (Ix κ) ℤ) (hH : ∀ l, (H l).IsHomogeneous k)
    (g : Fin r → Fin (projDeg x e) → MvPolynomial (Fin (D + 1)) ℤ)
    (hgh : ∀ j l, (g j l).IsHomogeneous (n + k))
    (hgv : ∀ j l, aeval (x ∘ e) (g j l) = secTrace x e (n + k) (aeval x (b j) * aeval x (H l)))
    {Cε : ℝ} (hCε : ∀ l, ∀ z ∈ pts (coordIdeal ℤ x),
      ‖eval z (map (Int.castRingHom ℂ) (H l))‖ ≤ Cε * m.ρ z ^ k)
    {B : ℝ} (hB : 0 ≤ B) (hsup : ∀ c : Fin r → ℂ, ∀ z ∈ pts (coordIdeal ℤ x),
      ‖∑ j, c j * secFun (b j) z‖ ^ 2 * wgt m n z ≤ B * bNormSq μ (fun j => secFun (b j)) (wgt m n) c)
    (c : Fin r → ℂ) :
    (star c ⬝ᵥ (((traceMat D (n + k) g).map (Int.cast : ℤ → ℂ))ᴴ * monoDiag D (n + k) (projDeg x e) *
      (traceMat D (n + k) g).map (Int.cast : ℤ → ℂ)) *ᵥ c).re ≤
      (projDeg x e : ℝ) ^ 3 * Cε ^ 2 * B * bNormSq μ (fun j => secFun (b j)) (wgt m n) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSandwich».«quad_upper_pull» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d

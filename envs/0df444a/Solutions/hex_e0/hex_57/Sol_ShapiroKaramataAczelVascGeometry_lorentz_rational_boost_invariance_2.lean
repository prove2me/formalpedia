-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.lorentz_rational_boost_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:05:25.945586+00:00
-- url     : https://prove2.me/submissions/1b5e0eb3-1126-44a1-bc37-b5ae97fb3884

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution (a₀ a₁ b₀ b₁ p q : Int) :
    let a₀' := (p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁;
    let a₁' := 2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁;
    let b₀' := (p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁;
    let b₁' := 2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁;
    a₀' ^ 2 - a₁' ^ 2 = (p ^ 2 - q ^ 2) ^ 2 * (a₀ ^ 2 - a₁ ^ 2) ∧
    a₀' * b₀' - a₁' * b₁' = (p ^ 2 - q ^ 2) ^ 2 * (a₀ * b₀ - a₁ * b₁) ∧
    (a₀' * b₀' - a₁' * b₁') ^ 2 - (a₀' ^ 2 - a₁' ^ 2) * (b₀' ^ 2 - b₁' ^ 2)
      = (p ^ 2 - q ^ 2) ^ 4 * ((a₀ * b₀ - a₁ * b₁) ^ 2 - (a₀ ^ 2 - a₁ ^ 2) * (b₀ ^ 2 - b₁ ^ 2)) := by
  dsimp only
  have h1 : ((p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁) ^ 2 - (2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁) ^ 2
      = (p ^ 2 - q ^ 2) ^ 2 * (a₀ ^ 2 - a₁ ^ 2) := by grind
  have h2 : ((p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁) ^ 2 - (2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁) ^ 2
      = (p ^ 2 - q ^ 2) ^ 2 * (b₀ ^ 2 - b₁ ^ 2) := by grind
  have h3 : ((p ^ 2 + q ^ 2) * a₀ + 2 * p * q * a₁) * ((p ^ 2 + q ^ 2) * b₀ + 2 * p * q * b₁)
        - (2 * p * q * a₀ + (p ^ 2 + q ^ 2) * a₁) * (2 * p * q * b₀ + (p ^ 2 + q ^ 2) * b₁)
      = (p ^ 2 - q ^ 2) ^ 2 * (a₀ * b₀ - a₁ * b₁) := by grind
  refine ⟨h1, h3, ?_⟩
  rw [h1, h2, h3]; grind

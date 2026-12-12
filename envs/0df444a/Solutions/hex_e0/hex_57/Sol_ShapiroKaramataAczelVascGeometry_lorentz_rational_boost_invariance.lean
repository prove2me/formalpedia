-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.lorentz_rational_boost_invariance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:17.307816+00:00
-- url     : https://prove2.me/submissions/7bfc937c-9a4f-41ee-80d4-e016a3d56dcc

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
  intro a0 a1 b0 b1
  refine ⟨?_, ?_, ?_⟩ <;> grind

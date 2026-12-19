-- Prove2me | solution 1 for OAI.DimensionTen.compositeChoi_range_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:48:17.302487+00:00
-- url     : https://prove2.me/submissions/cef92bb6-ba88-4788-bfdc-807a1e294524

import Theorems.hex_dc.hex_7f.Thm_OAI_DimensionTen_main_pair

open Matrix Complex
open scoped Matrix ComplexOrder

/-- The range criterion for `choi (phiTwo ∘ phiOne)` is the second component of the final
conjunct of the already-proved `OAI.DimensionTen.main_pair`, after substituting that theorem's
own identifications `Φ₁ = phiOne` and `Φ₂ = phiTwo`. -/
theorem solution :
    ∀ (u v : Fin 10 → ℂ) (w : Fin 10 × Fin 10 → ℂ),
      OAI.DimensionTen.choi (OAI.DimensionTen.phiTwo ∘ OAI.DimensionTen.phiOne) *ᵥ w
        = OAI.DimensionTen.productVector u v → u = 0 ∨ v = 0 := by
  obtain ⟨Φ₁, Φ₂, h1, h2, -, -, -, hrange, -⟩ := OAI.DimensionTen.main_pair
  subst h1
  subst h2
  exact hrange

-- Prove2me | Theorems.hex_39.hex_e2.Thm_Moise_homeomorph_cell2_extends
-- name    : Moise.homeomorph_cell2_extends
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:55:55.69798+00:00
-- url     : https://prove2.me/theorems/39e2c112-2b4a-5546-8819-e2e191db9f8e
-- title:
--   Extension of homeomorphisms between boundaries of 2-cells
-- statement:
--   Let $C_1$ and $C_2$ be topological $2$-cells. Every homeomorphism $f : \partial C_1 \to \partial C_2$ between their boundaries extends to a homeomorphism $f' : C_1 \to C_2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 5, Theorem 6, p. 44.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem homeomorph_cell2_extends (C₁ C₂ : Type*) [TopologicalSpace C₁] [TopologicalSpace C₂]
    (h₁ : IsCell 2 C₁) (h₂ : IsCell 2 C₂)
    (f : manifoldBoundary 2 C₁ ≃ₜ manifoldBoundary 2 C₂) :
    ∃ f' : C₁ ≃ₜ C₂,
      ∀ x : manifoldBoundary 2 C₁, f' x.1 = (f x).1 := by sorry

end Moise

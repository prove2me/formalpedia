-- Prove2me | Theorems.hex_21.hex_36.Thm_GrothendieckBessel_main
-- name    : GrothendieckBessel.main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:32:43.316757+00:00
-- url     : https://prove2.me/theorems/21368614-02a2-5601-b5dd-0d400a50f343
-- title:
--   Grothendieck Bessel: main
-- statement:
--   Comparator-facing proved counterpart to `GrothendieckBessel.main` in
--   `Showcase.lean`. The existing `main_withProof` entry point is retained.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Showcase_WithProofs.lean#L31-L40
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Showcase_WithProofs.lean#L31-L40

import Definitions.hex_69.hex_bc.Def_Lean_Code_Main
import Definitions.hex_fa.hex_7e.Def_Showcase_WithProofs
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
open GrothendieckBessel

theorem GrothendieckBessel.main
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) μ) ∧
      (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
      ∀ j k,
        ⟪x k, x j⟫_ℂ =
          ∫ t in unitInterval, f j t * star (f k t) := by sorry

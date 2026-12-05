-- Prove2me | solution 1 for AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:29.494795+00:00
-- url     : https://prove2.me/submissions/f51ff5e0-ec9c-4fa6-8d80-78da423a0fcc

import Mathlib
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

/-- Fibres of a smooth morphism of relative dimension $n$ have dimension at most $n$ -/
theorem _root_.solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n f] (y : ↥Y) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) ≤ n := by
  by_cases h : (f.base ⁻¹' {y}).Nonempty
  · exact le_of_eq
      (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f n y h)
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥(f.base ⁻¹' {y})) :=
      ⟨fun T ↦ by
        obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
        exact h ⟨x.val, x.property⟩⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

end

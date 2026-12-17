-- Prove2me | solution 1 for Young.Hybrid.outer_of_validInner
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:06.761337+00:00
-- url     : https://prove2.me/submissions/b535248e-0391-4efb-8625-b396d6bfae16

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Theorems.hex_16.hex_ed.Thm_Young_Hybrid_outer_mul
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/















/-! ### The outer tuple depends only on smooth parts -/



























end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- An admissible inner pair over `o` recovers `o`. -/
theorem solution {A B : Finset ℕ} (hA : 0 ∉ A) (hB : 0 ∉ B)
    {o : ℕ × ℕ × ℕ × ℕ × ℕ} (ho : o ∈ (A ×ˢ B).image fun x ↦ outer x.1 x.2) {x : ℕ × ℕ}
    (hx : validInner A B o x) : outer (x.1 * oX₁ o) (x.2 * oX₂ o) = o := by
  obtain ⟨⟨q₁, q₂⟩, _, rfl⟩ := mem_image.1 ho
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  have hx1 : x.1 ≠ 0 := fun h ↦ hA (by rw [h, zero_mul] at h1; exact h1)
  have hx2 : x.2 ≠ 0 := fun h ↦ hB (by rw [h, zero_mul] at h2; exact h2)
  exact (outer_mul hx1 hx2 h3 h4 h5).1

-- Prove2me | Theorems.hex_3a.hex_82.Thm_GaussianResidueCharacter_mod_nine_cubic_character
-- name    : GaussianResidueCharacter.mod_nine_cubic_character
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T12:54:18.020303+00:00
-- url     : https://prove2.me/theorems/3a82c7c0-5e29-5744-8b01-69a79d6de8d4
-- title:
--   A cubic character of Gaussian residues modulo nine
-- statement:
--   For $z\in\mathbb Z[i]$ nonzero modulo $3$, define $t(z)$ by reducing $\operatorname{Im}(z^8)/3$ modulo $3$. The imaginary part is divisible by $3$ because a nonzero Gaussian residue modulo $3$ has eighth power $1$.
--
--   The map depends only on the two coordinates of $z$ modulo $9$. It takes products to sums, reverses sign under conjugation, and is invariant under multiplication by a fourth root of unity. Its value on a rational integer is zero.
-- source:
--   Gaussian cubic basin and ray character, section “Cubic splitting and the Gaussian ray character” (Lean handoff D7).

import Mathlib

theorem GaussianResidueCharacter.mod_nine_cubic_character :
    let G := QuadraticAlgebra ℤ (-1) 0
    let nonzero : G → Prop := fun z => (z.re : ZMod 3) ≠ 0 ∨ (z.im : ZMod 3) ≠ 0
    let t : G → ZMod 3 := fun z => ((z ^ 8).im / 3 : ℤ)
    (∀ z w, nonzero z → nonzero w → t (z * w) = t z + t w) ∧
    (∀ z, nonzero z → t (star z) = -t z) ∧
    (∀ u z, u ^ 4 = 1 → t (u * z) = t z) ∧
    (∀ n : ℤ, t (n : G) = 0) ∧
    (∀ z w, nonzero z → nonzero w →
      (z.re : ZMod 9) = (w.re : ZMod 9) → (z.im : ZMod 9) = (w.im : ZMod 9) →
      t z = t w) := by sorry

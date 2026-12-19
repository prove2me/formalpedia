-- Prove2me | Theorems.hex_3d.hex_52.Thm_Gaps246_color_mismatch_bound
-- name    : Gaps246.color_mismatch_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:20:27.98476+00:00
-- url     : https://prove2.me/theorems/3d520736-9265-5548-8889-b289389494a9
-- title:
--   Off-diagonal bound for a finite product of coordinate kernels
-- statement:
--   Encode each index by a partial coloring with $k$ colors. Assume the family is closed under retaining common colors. For the product kernel with local entries $1$ on a common blank, $p_i-1$ on a common color, $-1$ on distinct colors and zero on a lone blank, bound the off-diagonal form by the diagonal weight sum times $M^2(\prod_i(1+k^2/(p_i-1)^2)-1)$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), ForMathlib/NumberTheory and the enlarged sieve definitions, with a prime-coordinate argument. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Mathlib
open Finset

theorem Gaps246.color_mismatch_bound {k : ℕ} {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (p : ι → ℝ) (hp : ∀ i, 1 < p i)
    (D : Finset α) (c : α → ι → Option (Fin k)) (inj : Set.InjOn c D)
    (meet : α → α → α) (closed : ∀ a ∈ D, ∀ b ∈ D, meet a b ∈ D)
    (shared : ∀ a ∈ D, ∀ b ∈ D, ∀ i, c (meet a b) i = if c a i = c b i then c a i else none)
    (z : α → ℝ) (M : ℝ) (hm : 0 ≤ M) :
    let H := fun a => ∏ i, if c a i = none then (1:ℝ) else p i - 1
    let K := fun a b => ∏ i, if c a i = c b i then
        (if c a i = none then (1:ℝ) else p i - 1)
      else if c a i = none ∨ c b i = none then 0 else -1
    (∀ a ∈ D, |z a| ≤ M / H a) →
    (∑ a ∈ D, ∑ b ∈ D, K a b * z a * z b) - (∑ a ∈ D, H a * (z a)^2) ≤
      M^2 * (∑ a ∈ D, 1 / H a) * ((∏ i, (1+(k:ℝ)^2/(p i-1)^2))-1) := by sorry

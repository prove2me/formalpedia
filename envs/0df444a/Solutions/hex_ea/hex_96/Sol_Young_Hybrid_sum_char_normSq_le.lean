-- Prove2me | solution 1 for Young.Hybrid.sum_char_normSq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:07.532467+00:00
-- url     : https://prove2.me/submissions/bbea9375-6ff3-4b60-97c8-eeffdf3b54e2

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Theorems.hex_7c.hex_79.Thm_ElliottHalberstam_sum_characters_normSq
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/











/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]







end zmod

/-! ### One modulus `q` -/









end Young.Hybrid



open Finset ElliottHalberstam
open Young
open Young.Hybrid
variable {k : ℕ} [NeZero k]

/-- Orthogonality of the characters mod `k`, for a sum over a finite set:
`∑_θ |∑_n d_n θ(c_n)|² ≤ φ(k) ∑_{j mod k} |∑_{c_n = j} d_n|²`. -/
theorem solution (t : Finset ℕ) (d : ℕ → ℂ) (c : ℕ → ZMod k) :
    ∑ θ : DirichletCharacter ℂ k, ‖∑ n ∈ t, d n * θ (c n)‖ ^ 2 ≤
      k.totient * ∑ j : ZMod k, ‖∑ n ∈ t with c n = j, d n‖ ^ 2 := by
  have h1 : ∀ θ : DirichletCharacter ℂ k,
      ∑ n ∈ t, d n * θ (c n) = ∑ j : ZMod k, θ j * ∑ n ∈ t with c n = j, d n := by
    intro θ
    rw [← sum_fiberwise t c (fun n ↦ d n * θ (c n))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2, mul_comm]
  simp_rw [h1]
  rw [sum_characters_normSq]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)

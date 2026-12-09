-- Prove2me | Theorems.hex_3d.hex_2c.Thm_DiazModulus_two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank
-- name    : DiazModulus.two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:42.525548+00:00
-- url     : https://prove2.me/theorems/3d2ca71c-6b6f-512a-a112-a7693111cd8e
-- title:
--   Theorem D, Step 1: if ψ vanishes on F² and F ⊆ P_m, then 2 dim F ≤ 2 dim(F ∩ K) + m + 1 − dim K, K the Hankel kernel of ψ on P_m
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. Let $k$ be a field, $m \ge 0$, $F \subseteq P_m$ a subspace, $\psi$ a $k$-linear form on $k[X]$ vanishing on $F^2$, and $K$ its Hankel kernel on $P_m$. Then $2 \dim F \le 2 \dim(F \cap K) + (m + 1 - \dim K)$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 1 (F is isotropic, so its image in P_m / ker B_ψ has dimension at most ρ/2). Standard, in any characteristic. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 1: `F` is isotropic for `B_ψ`, so its image in `P_m / ker B_ψ` has dimension `≤ ρ/2`. -/
theorem two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank {k : Type*} [Field k] (m : ℕ) (F K : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hK : ∀ f : k[X], f ∈ K ↔ (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)) :
    2 * Module.finrank k F ≤ 2 * Module.finrank k ↥(F ⊓ K) + (m + 1 - Module.finrank k K) := by
  sorry

end DiazModulus

-- Prove2me | Theorems.hex_08.hex_e9.Thm_DiazModulus_exists_pencil_finrank_ker_ge_of_le_subalgebra_mul
-- name    : DiazModulus.exists_pencil_finrank_ker_ge_of_le_subalgebra_mul
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:54.509776+00:00
-- url     : https://prove2.me/theorems/08e9a65d-211e-526d-b831-f31d1281b219
-- title:
--   Corollary T4, pencil form, over any field: if F ⊆ N(w, B, f₀), B of codimension p ≥ 2 and dim F = n, some independent a, b have dim{z : az, bz ∈ F} ≥ 2n − m − 1
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, n, p \ge 0$, $w$ nonzero with $\deg w \le m + 1$, $f_0$ coprime to $w$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$ and $p \ge 2$, $N = \{f \in P_m : \bar f = b \bar f_0 \text{ for some } b \in B\}$, and $F \subseteq N$ a subspace of dimension $n$. Then there are linearly independent $a, b \in k[X]$ with $2n \le \dim\{z \in k[X] : az \in F,\ bz \in F\} + m + 1$.
-- source:
--   Corollary T4 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) (τ(F) ≥ 2n − m − 1), in pencil form; its Lemmas G and H are replaced by linear algebra in k[X]/(w) over any field, instead of glued curves and Riemann–Roch. Proved from DiazModulus.finrank_degreeLT_mk_mem_subalgebra_mul_eq and DiazModulus.exists_pencil_finrank_ker_subalgebra_mul_ge. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Corollary T4 (pencil form): `F ⊆ N(w, B, f₀)`, `dim F = n`, `p ≥ 2` give a pencil with
`dim {z : az, bz ∈ F} ≥ 2n − m − 1`. -/
theorem exists_pencil_finrank_ker_ge_of_le_subalgebra_mul {k : Type*} [Field k] (n m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (F : Submodule k k[X]) (hFN : F ≤ N) (hdim : Module.finrank k F = n) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      2 * n ≤ Module.finrank k ↥(F.comap (LinearMap.mulLeft k a) ⊓ F.comap (LinearMap.mulLeft k b)) + (m + 1) := by
  sorry

end DiazModulus

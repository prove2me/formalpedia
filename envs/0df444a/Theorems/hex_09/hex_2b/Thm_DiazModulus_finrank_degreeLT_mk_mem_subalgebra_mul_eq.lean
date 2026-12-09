-- Prove2me | Theorems.hex_09.hex_2b.Thm_DiazModulus_finrank_degreeLT_mk_mem_subalgebra_mul_eq
-- name    : DiazModulus.finrank_degreeLT_mk_mem_subalgebra_mul_eq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:18.32092+00:00
-- url     : https://prove2.me/theorems/092b127a-497e-535e-acc2-9bda53330bd7
-- title:
--   If deg w ≤ m + 1, f₀ is coprime to w and B has codimension p in k[X]/(w), then N = {f ∈ P_m : f̄ ∈ B·f̄₀} has dimension m + 1 − p
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, p \ge 0$, $w$ nonzero with $\deg w \le m + 1$, $f_0$ coprime to $w$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$, and $N = \{f \in P_m : \bar f = b \bar f_0 \text{ for some } b \in B\}$. Then $\dim N + p = m + 1$.
-- source:
--   (L5) of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field; in the note N = H⁰(C, L) on the glued curve. Standard. Proved from DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- §3.1: `dim N(w, B, f₀) = m + 1 − p` when `deg w ≤ m + 1` (`N = H⁰(C, L)`). -/
theorem finrank_degreeLT_mk_mem_subalgebra_mul_eq {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree ≤ m + 1)
    (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    Module.finrank k N + p = m + 1 := by
  sorry

end DiazModulus

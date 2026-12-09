-- Prove2me | Theorems.hex_25.hex_d8.Thm_DiazModulus_finrank_pencil_ker_subalgebra_mul_add_ge
-- name    : DiazModulus.finrank_pencil_ker_subalgebra_mul_add_ge
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:27.025896+00:00
-- url     : https://prove2.me/theorems/25d8fd23-b875-5d69-8e68-34acbcf389d6
-- title:
--   Proposition U, over any field: q₁, q₂ of degree ≤ r orthogonal to B, qᵢ = δqᵢ′ with q₁′, q₂′ coprime, give dim{x : q₁′x, q₂′x ∈ N} + r + 3p ≥ m + 1 + ρ
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, \rho, p, r \ge 0$, $w$ of degree exactly $\rho \ge 1$, $f_0$ coprime to $w$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$, and $N = \{f \in P_m : \bar f = b \bar f_0 \text{ for some } b \in B\}$. Let $q_1, q_2$ be linearly independent polynomials of degree at most $r$ such that, for $q = q_1$ and $q = q_2$, the coefficient of $X^{\rho-1}$ in the remainder of $fq$ modulo $w$ is $0$ for every $f$ with $\bar f \in B$. Let $q_1 = \delta q_1'$ and $q_2 = \delta q_2'$ with $q_1', q_2'$ coprime. Then $m + 1 + \rho \le \dim\{x \in k[X] : q_1' x \in N,\ q_2' x \in N\} + r + 3p$.
-- source:
--   Proposition U of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field: the codimension of V = {y : q̄₁′y, q̄₂′y ∈ B} by duality (rank of the transpose), and the relations (q̄₂b, −q̄₁b), b ∈ B, with Bezout through δ. Proved from DiazModulus.finrank_adjoinRoot_eq_natDegree, DiazModulus.residue_pairing_degreeLT_nondegenerate and DiazModulus.finrank_ker_mul_adjoinRoot_mk_le_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Elementary Lemma G, Proposition U (pencil form, any field): for independent `q₁, q₂` of degree
`≤ r` with classes in `B^⊥`, and `qᵢ = δ qᵢ′` with `q₁′, q₂′` coprime,
`dim {x : q₁′x, q₂′x ∈ N} ≥ (m + 1 − p) − (r + 2p − ρ)`. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge {k : Type*} [Field k] (m ρ p r : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (h1 : 1 ≤ ρ) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (q₁ q₂ : k[X]) (hq : LinearIndependent k ![q₁, q₂]) (hr₁ : q₁.natDegree ≤ r)
    (hr₂ : q₂.natDegree ≤ r)
    (hB₁ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₁) % w).coeff (ρ - 1) = 0)
    (hB₂ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₂) % w).coeff (ρ - 1) = 0)
    (δ q₁' q₂' : k[X]) (hd₁ : q₁ = δ * q₁') (hd₂ : q₂ = δ * q₂') (hcop : IsCoprime q₁' q₂') :
    m + 1 + ρ ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k q₁') ⊓ N.comap (LinearMap.mulLeft k q₂')) + r + 3 * p := by
  sorry

end DiazModulus

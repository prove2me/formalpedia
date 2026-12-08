-- Prove2me | Theorems.hex_2a.hex_f9.Thm_BipartiteQS_Semigroup_lemma_2_10
-- name    : BipartiteQS.Semigroup.lemma_2_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:10.956009+00:00
-- url     : https://prove2.me/theorems/2af9aab1-1766-51b1-bc92-73d79b2c672a
-- title:
--   Lemma 2.10 — in a graded domain with a grading-preserving action, nonzero invariant pieces $(R^G)_\tau$, $(R^G)_{\tau'}$ give $(R^G)_{\tau+\tau'}\ne0$
-- statement:
--   Let $R$ be a graded ring without zero divisors, with graded pieces $R_\tau$ indexed by an additive monoid, and let a monoid $G$ act on $R$ by ring endomorphisms preserving the grading (for a group $G$, as in the thesis, these are ring automorphisms). If $(R^G)_\tau\ne0$ and $(R^G)_{\tau'}\ne0$, i.e. $R_\tau$ and $R_{\tau'}$ contain nonzero $G$-invariant elements, then $(R^G)_{\tau+\tau'}\ne0$.
--
--   Differences from the source:
--   - reading: 'Let G also act on R' → a MulSemiringAction of G on R (action by ring endomorphisms); reason: the lemma speaks of the ring of invariants R^G, which needs the action to respect the ring structure; in the application U(d) acts by algebra automorphisms of Q_d ⊗ Q_d ⊗ (Q_d)⋆
--   - generalization: G a group (the thesis's groups, here U(d) and SU(m) × SU(n)) → G any monoid (Monoid G); reason: a group acting by ring automorphisms is a monoid acting by ring endomorphisms, so the statement specializes to the thesis's
--   - encoding: graded ring with pieces R_τ; (R^G)_τ → Mathlib GradedRing 𝒜 with AddSubgroup pieces over an additive monoid ι; (R^G)_τ = G-fixed elements of 𝒜 τ; reason: same objects
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 2.10, p. 42

import Mathlib

set_option autoImplicit false

namespace BipartiteQS.Semigroup

/-- **Lemma 2.10** (p. 42). Let `R` be a graded ring without zero divisors, with graded pieces
`R_τ`, and let `G` act on `R` (by ring automorphisms) preserving the grading. If the invariant
graded pieces `(R^G)_τ` and `(R^G)_{τ'}` are nonzero, then so is `(R^G)_{τ+τ'}`. -/
theorem lemma_2_10 {ι R G : Type} [DecidableEq ι] [AddMonoid ι] [Ring R] [NoZeroDivisors R]
    (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G R]
    (hpres : ∀ (g : G) (τ : ι) (x : R), x ∈ 𝒜 τ → g • x ∈ 𝒜 τ) (τ τ' : ι)
    (h₁ : ∃ a ∈ 𝒜 τ, (∀ g : G, g • a = a) ∧ a ≠ 0)
    (h₂ : ∃ b ∈ 𝒜 τ', (∀ g : G, g • b = b) ∧ b ≠ 0) :
    ∃ c ∈ 𝒜 (τ + τ'), (∀ g : G, g • c = c) ∧ c ≠ 0 := by sorry

end BipartiteQS.Semigroup

-- Prove2me | Theorems.hex_23.hex_a0.Thm_KDistinctLB_lemma_5_3
-- name    : KDistinctLB.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:43.252364+00:00
-- url     : https://prove2.me/theorems/23a0836d-8fca-5c8e-9565-5310f659030e
-- title:
--   Lemma 5.3 — local alterations: $K\|M_\rho\Upsilon^-\phi\|^2\le C_0K'\|\Upsilon^-\phi\|^2$
-- statement:
--   Let $M$ be a collection of partitions with the uniform distribution, $M_\rho\subseteq M$, $L^+$ a knowledge system, $\phi=\sum_\sigma\alpha_\sigma|\hat\sigma\rangle$ with $\alpha_\sigma=0$ whenever $|\sigma|>t$, $P=\{(\mu,\tau):\mu\in M,\ \tau\in\mathbb Z_q^\mu,\ |\tau|\le t\}$ and $\beta^-[\mu,\tau]=\sum_{\sigma\in S^-[\mu,\tau]}\alpha_\sigma$ (Eq. (5.2)). Suppose that every $(\mu,\tau)\in P$ with $\mu\in M_\rho$ has a finite set $\Delta_{\mu,\tau}$ of labels and, for each $d\in\Delta_{\mu,\tau}$, a set $N_{\mu,\tau,d}\subseteq P$ with
--   $$|\beta^-[\mu,\tau]|^2\le C_0\sum_{(\mu',\tau')\in N_{\mu,\tau,d}}|\beta^-[\mu',\tau']|^2 . \tag{5.4}$$
--   Let $K\le|\Delta_{\mu,\tau}|$ for all such $(\mu,\tau)$, and let $K'$ bound, for every $(\mu',\tau')\in P$, the number of triples $(\mu,\tau,d)$ with $(\mu',\tau')\in N_{\mu,\tau,d}$. Then
--   $$K\,\|M_\rho\Upsilon^-\phi\|^2\le C_0\,K'\,\|\Upsilon^-\phi\|^2,$$
--   which is (5.5), $\|M_\rho\Upsilon^-\phi\|=O(\sqrt{K'/K})\,\|\Upsilon^-\phi\|$, with the explicit constant $\sqrt{C_0}$.
--
--   **Formalization Note** $M_\rho$ is given by a fixed response $\rho$ and an arbitrary correctness relation, which realizes every subset of $M$.
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - generalization: the types M are partitions of [n] → the types M carry a map part : M → partitions; reason: an injective map is the paper's setting; the same statement covers highlighted partitions (Section 6), whose underlying partitions repeat
--   - encoding: K the minimum of |Δ_{μ,τ}|, K' the maximum number of triples → K any lower bound, K' any upper bound; reason: equivalent: the minimum and maximum are such bounds, and a smaller K or larger K' weakens the conclusion
--   - generalization: O(1) in (5.4) and O(√(K'/K)) in (5.5) → an explicit constant C₀ ≥ 0 in (5.4) and the conclusion K‖M_ρΥ⁻ϕ‖² ≤ C₀K'‖Υ⁻ϕ‖²; reason: the explicit form is what the proof shows; it implies (5.5) and stays meaningful when K = 0
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 30, Lemma 5.3

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

namespace KDistinctLB

/-- **Lemma 5.3** (Local Alterations; arXiv:2604.05133v2, p. 30). Relaxed Equal Element Problem on
a collection `M` with the uniform distribution, `M_ρ ⊆ M` (given by the correct answers and a
fixed `ρ`), a knowledge system `L⁺`, `ϕ = Σ_σ α_σ|σ̂⟩ ∈ X_{≤t}` (`α_σ = 0` for `|σ| > t`),
`P = {(μ,τ) : |τ| ≤ t}` and `β⁻[μ,τ] = Σ_{σ∈S⁻[μ,τ]} α_σ` (Eq. (5.2)). Suppose every
`(μ,τ) ∈ P` with `μ ∈ M_ρ` has a finite label set `Δ_{μ,τ}` and for each label `d` a set
`N_{μ,τ,d} ⊆ P` with `|β⁻[μ,τ]|² ≤ C₀ Σ_{(μ',τ')∈N_{μ,τ,d}} |β⁻[μ',τ']|²` (Eq. (5.4)); let `K`
be at most every `|Δ_{μ,τ}|` and `K'` at least the number of triples `(μ,τ,d)` with
`(μ',τ') ∈ N_{μ,τ,d}` for every `(μ',τ')`. Then `K ‖M_ρΥ⁻ϕ‖² ≤ C₀ K' ‖Υ⁻ϕ‖²`, i.e.
`‖M_ρΥ⁻ϕ‖ = O(√(K'/K)) ‖Υ⁻ϕ‖` (Eq. (5.5)). -/
theorem lemma_5_3 {n q : ℕ} [NeZero q] {Ty R D : Type*} [Fintype R]
    (Mc : Finset Ty) (part : Ty → Setoid (Fin n)) (correct : Ty → R → Prop) (ρ : R)
    (L : Mc → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) (t : ℕ) (α : Inp n q → ℂ)
    (hα : ∀ σ, t < (supp σ).card → α σ = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (Δ : RelaxedIdx (fun μ : Mc => part μ.1) q → Finset D)
    (N : RelaxedIdx (fun μ : Mc => part μ.1) q → D →
      Finset (RelaxedIdx (fun μ : Mc => part μ.1) q))
    (hNP : ∀ p d, ∀ p' ∈ N p d, (suppB (part p'.1.1) p'.2).card ≤ t)
    (h54 : ∀ p : RelaxedIdx (fun μ : Mc => part μ.1) q, (suppB (part p.1.1) p.2).card ≤ t →
      correct p.1.1 ρ → ∀ d ∈ Δ p,
        ‖∑ σ ∈ SsetL (part p.1.1) (Lminus L p.1) p.2, α σ‖ ^ 2 ≤
          C₀ * ∑ p' ∈ N p d, ‖∑ σ ∈ SsetL (part p'.1.1) (Lminus L p'.1) p'.2, α σ‖ ^ 2)
    (K K' : ℕ)
    (hK : ∀ p : RelaxedIdx (fun μ : Mc => part μ.1) q, (suppB (part p.1.1) p.2).card ≤ t →
      correct p.1.1 ρ → K ≤ (Δ p).card)
    (hK' : ∀ p' : RelaxedIdx (fun μ : Mc => part μ.1) q,
      ∑ p ∈ Finset.univ.filter (fun p : RelaxedIdx (fun μ : Mc => part μ.1) q =>
          (suppB (part p.1.1) p.2).card ≤ t ∧ correct p.1.1 ρ),
        ((Δ p).filter fun d => p' ∈ N p d).card ≤ K') :
    (K : ℝ) * ‖app ((relaxedUniform (q := q) Mc part correct).Mrho ρ)
        (app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L))
          (∑ σ, α σ • fourier σ))‖ ^ 2 ≤
      C₀ * K' * ‖app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L))
          (∑ σ, α σ • fourier σ)‖ ^ 2 := by sorry

end KDistinctLB

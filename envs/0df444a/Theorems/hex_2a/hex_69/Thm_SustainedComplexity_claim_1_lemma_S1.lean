-- Prove2me | Theorems.hex_2a.hex_69.Thm_SustainedComplexity_claim_1_lemma_S1
-- name    : SustainedComplexity.claim_1_lemma_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:01.041264+00:00
-- url     : https://prove2.me/theorems/2a69f6d8-8f1b-5808-9f67-9d41cc8ee132
-- title:
--   Claim 1 (proof of Lemma S1) — (H1)_{n+1} for 0 < J_n < min{1, ξ, α/(2C₁k + C₂k), λ/(C₂k)} and g_n > k(2C₀/J_n + 2C₁ + C₂)
-- statement:
--   Setting (the induction step of the proof of Lemma S1): $n\ge1$, $k\ge1$; $(H1)_n$ and $(H2)_n$ hold, the latter with real analytic branches $\tilde E_\mu=\tilde E^{(n)}_\mu$ of $\tilde H_n(x)$ on the open interval $I_n=(a,b)$; $\xi>0$ and $\xi_0$ with $[\xi_0-\xi,\xi_0+\xi]\subseteq I_n$ on which $\sum m_\mu\tilde E_\mu$, $\sum m_\mu\tilde E'_\mu$, $\sum m_\mu\tilde E''_\mu$ vanish for no multiplicity vector $m$; $h_n=\xi_0$; $\lambda=\min_{m,\,|x-h_n|\le\xi}|\sum_\mu m_\mu\tilde E'_\mu(x)|$.
--
--   Claim 1: with $\alpha=\min_{m,\,|x-h_n|\le\xi}|\sum_\mu m_\mu\tilde E_\mu(x)|$ and positive bounds $C_0,C_1,C_2$ of $|\tilde E_\mu|,|\tilde E'_\mu|,|\tilde E''_\mu|$ on $(h_n-\xi,h_n+\xi)$, $(H1)_{n+1}$ holds whenever $0<J_n<\min\{1,\xi,\alpha/(2C_1k+C_2k),\lambda/(C_2k)\}$ and $g_n>k(2C_0/J_n+2C_1+C_2)$.
--
--   Differences from the source:
--   - reading: (H2)_n, ξ, ξ₀, α, λ, χ as introduced in the proof → the interval I_n = (a, b), the branches, ξ, ξ₀ and the minima α, λ, χ (sInf over multiplicity vectors and |x − h_n| ≤ ξ, attained) are binders with their defining properties; reason: the claim lives inside the induction step; its objects are fixed by the text before it
--   - encoding: new parameters h_n, g_n, J_n of H_{n+1} → the sequences h, g, J updated at index n − 1 (h_n = ξ₀); reason: qubit j is index j − 1; H_n does not read index n − 1
--   - generalization: for some C₀, C₁, C₂ > 0 (upper bounds of Ẽ, Ẽ′, Ẽ″ on (h_n − ξ, h_n + ξ)) → for every choice of positive bounds C₀, C₁, C₂ of |Ẽ_μ|, |Ẽ′_μ|, |Ẽ″_μ| there; reason: the proof uses only that C₀, C₁, C₂ are such bounds; the paper's constants are one choice
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Claim 1 in the proof of Lemma S1, SM p. 8 (PDF 17)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_dd.hex_17.Def_SustainedComplexity_Chain
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Claim 1 (proof of Lemma S1).** arXiv:2609.26885v2, Claim 1 in the proof of Lemma S1,
SM p. 8 (PDF 17).

Induction step, part 1. Assume `(H1)_n` and `(H2)_n`, the latter witnessed by real analytic
branches `f μ = Ẽ^{(n)}_μ` of `H̃_n(x)` on the open interval `I_n = (a, b)`. Let `ξ > 0`, `ξ₀` with
`[ξ₀ − ξ, ξ₀ + ξ] ⊆ I_n` on which `∑ m_μ Ẽ_μ`, `∑ m_μ Ẽ'_μ`, `∑ m_μ Ẽ''_μ` vanish for no multiplicity
vector `m`; set `h_n = ξ₀`; let `α`, `λ` be the minima of `|∑ m_μ Ẽ_μ(x)|`, `|∑ m_μ Ẽ'_μ(x)|` over
the multiplicity vectors and `|x − h_n| ≤ ξ`; and let `C₀, C₁, C₂ > 0` bound `|Ẽ_μ|`, `|Ẽ'_μ|`,
`|Ẽ''_μ|` on `(h_n − ξ, h_n + ξ)`. Then `(H1)_{n+1}` holds for
`0 < J_n < min{1, ξ, α/(2C₁k + C₂k), λ/(C₂k)}` and `g_n > k(2C₀/J_n + 2C₁ + C₂)`.
The new parameters of `H_{n+1}` are `h_n = ξ₀`, `g_n`, `J_n` at index `n − 1`. -/
theorem claim_1_lemma_S1 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (h g J : ℕ → ℝ)
    (hH1 : HypH1 n k h g J) (a b : ℝ) (f : Config (Fin n) → ℝ → ℝ)
    (hf : IsAnalyticBranches n h g J a b f)
    (hf2 : ∀ m, IsMultiplicityVector k m →
      ¬ ∀ x ∈ Set.Ioo a b, ∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x = 0)
    (ξ₀ ξ : ℝ) (hξ : 0 < ξ) (hI : Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ⊆ Set.Ioo a b)
    (hnz : ∀ m, IsMultiplicityVector k m → ∀ x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ),
      ∑ μ, (m μ : ℝ) * f μ x ≠ 0 ∧ ∑ μ, (m μ : ℝ) * deriv (f μ) x ≠ 0 ∧
        ∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x ≠ 0)
    (lam : ℝ)
    (hlam : lam = sInf {y : ℝ | ∃ (m : Config (Fin n) → ℤ) (x : ℝ), IsMultiplicityVector k m ∧
      x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ∧ y = |∑ μ, (m μ : ℝ) * deriv (f μ) x|})
    (α : ℝ)
    (hα : α = sInf {y : ℝ | ∃ (m : Config (Fin n) → ℤ) (x : ℝ), IsMultiplicityVector k m ∧
      x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ∧ y = |∑ μ, (m μ : ℝ) * f μ x|})
    (C₀ C₁ C₂ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hbd : ∀ μ, ∀ x ∈ Set.Ioo (ξ₀ - ξ) (ξ₀ + ξ),
      |f μ x| ≤ C₀ ∧ |deriv (f μ) x| ≤ C₁ ∧ |deriv (deriv (f μ)) x| ≤ C₂)
    (Jn gn : ℝ) (hJ0 : 0 < Jn)
    (hJ : Jn < min (min 1 ξ) (min (α / (2 * C₁ * k + C₂ * k)) (lam / (C₂ * k))))
    (hg : (k : ℝ) * (2 * C₀ / Jn + 2 * C₁ + C₂) < gn) :
    HypH1 (n + 1) k (Function.update h (n - 1) ξ₀) (Function.update g (n - 1) gn)
      (Function.update J (n - 1) Jn) := by sorry

end SustainedComplexity

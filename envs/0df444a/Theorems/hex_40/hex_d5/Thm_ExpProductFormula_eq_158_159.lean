-- Prove2me | Theorems.hex_40.hex_d5.Thm_ExpProductFormula_eq_158_159
-- name    : ExpProductFormula.eq_158_159
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:18.679252+00:00
-- url     : https://prove2.me/theorems/40d5d6a3-1640-56e6-9f72-e10fe032928d
-- title:
--   Eqs. (158)–(159): the transverse Ising model maps to a classical Ising model with one more dimension (corrected: the constant e^{nNδₙ} is kept)
-- statement:
--   For the transverse Ising model (148) on a finite set of $N$ sites with bonds $P$, couplings $J_{ij}$ and $\beta\Gamma>0$, with $\gamma_n,\delta_n$ of (157) and $-\beta H_n=\frac\beta n\sum_{m=0}^{n-1}\sum_{\langle i,j\rangle}J_{ij}\sigma^{(m)}_i\sigma^{(m)}_j+\gamma_n\sum_{m=0}^{n-1}\sum_i\sigma^{(m)}_i\sigma^{(m+1)}_i$, $\sigma^{(n)}\equiv\sigma^{(0)}$ (159): (a) for every $n\ge1$, $\operatorname{Tr}(e^{-(\beta/n)A}e^{-(\beta/n)B})^n=e^{nN\delta_n}\sum_{\{\sigma^{(m)}_i\}}e^{-\beta H_n}$; (b) $Z=\operatorname{Tr}e^{-\beta(A+B)}=\lim_{n\to\infty}e^{nN\delta_n}\sum_{\{\sigma^{(m)}_i\}}e^{-\beta H_n}$.
--
--   Differences from the source:
--   - correction: Z = lim_{n→∞} Σ e^{−βHₙ} "where we dropped a constant term due to δₙ" (158) → Z = lim_{n→∞} e^{nNδₙ} Σ e^{−βHₙ}, and the finite-n identity with the factor; reason: e^{nNδₙ} = ((1/2) sinh(2βΓ/n))^{nN/2} → 0 as n → ∞ (N ≥ 1), so the bare sum Σ e^{−βHₙ} = Tr(…)ⁿ/e^{nNδₙ} → ∞ while Z is finite; the dropped constant cannot be dropped inside the limit (counterexample: one site, no bonds, β = Γ = 1: Σ e^{−βHₙ} = Tr(e^{σˣ/n})ⁿ/e^{nδₙ} = 2cosh 1/((1/2)sinh(2/n))^{n/2} → ∞)
--   - reading: β, Γ (inverse temperature and transverse field) → βΓ > 0; reason: the logarithms in (157) require βΓ/n > 0; the physical case β > 0, Γ > 0 is included; excluded: Γ = 0 and βΓ < 0
--   - generalization: a square lattice (Fig. 7), bonds ⟨i,j⟩ → any finite set of sites and any finite set of (ordered) bonds with real couplings; reason: specializes to the paper's lattice; p. 20: "in general, a d-dimensional quantum system"
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (158)–(159), p. 20

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

open NormedSpace Filter Topology Matrix

namespace ExpProductFormula

/-- Eqs. (158)–(159) (arXiv:math-ph/0506007v1, p. 20; corrected: the constant factor
`e^{nNδₙ}` dropped in (158) is restored). Transverse Ising model (148) on a finite set `Λ` of
`N` sites with bonds `P` and couplings `J`, `A = −∑_{⟨i,j⟩} J_{ij}σᶻᵢσᶻⱼ`, `B = −Γ∑ᵢσˣᵢ`, with
`βΓ > 0`; `γₙ = −(1/2) log tanh(βΓ/n)`, `δₙ = (1/2) log((1/2) sinh(2βΓ/n))` (Eq. (157)) and the
classical Hamiltonian
`−βHₙ = (β/n) ∑_{m=0}^{n−1} ∑_{⟨i,j⟩} J_{ij} σ⁽ᵐ⁾ᵢσ⁽ᵐ⁾ⱼ + γₙ ∑_{m=0}^{n−1} ∑ᵢ σ⁽ᵐ⁾ᵢσ⁽ᵐ⁺¹⁾ᵢ`
on `n` layers with periodic boundary conditions `σ⁽ⁿ⁾ ≡ σ⁽⁰⁾` (Eq. (159)):
(a) for every `n ≥ 1`, `Tr (e^{−(β/n)A} e^{−(β/n)B})ⁿ = e^{nNδₙ} ∑_{σ} e^{−βHₙ(σ)}`;
(b) `Z = Tr e^{−β(A+B)} = lim_{n→∞} e^{nNδₙ} ∑_{σ} e^{−βHₙ(σ)}` (the quantum model maps to an
Ising model with one more dimension). -/
theorem eq_158_159 {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (P : Finset (Λ × Λ))
    (J : Λ × Λ → ℝ) (β Γ : ℝ) (hβΓ : 0 < β * Γ) :
    (∀ n : ℕ, 1 ≤ n →
      trace ((exp ((-(β / n)) • isingA P J) * exp ((-(β / n)) • isingB Γ)) ^ n) =
        ((Real.exp (n * Fintype.card Λ * deltaT (β * Γ / n)) *
          ∑ σ : Fin n → Λ → Fin 2, Real.exp (negBetaH P J β Γ n σ) : ℝ) : ℂ)) ∧
    Tendsto (fun n : ℕ => ((Real.exp (n * Fintype.card Λ * deltaT (β * Γ / n)) *
          ∑ σ : Fin n → Λ → Fin 2, Real.exp (negBetaH P J β Γ n σ) : ℝ) : ℂ)) atTop
      (𝓝 (trace (exp ((-β) • (isingA P J + isingB Γ))))) := by sorry

end ExpProductFormula

-- Prove2me | Theorems.hex_14.hex_61.Thm_PhotonicLXEB_eq_E48_E50
-- name    : PhotonicLXEB.eq_E48_E50
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:59.070468+00:00
-- url     : https://prove2.me/theorems/1461a813-9f7f-5f1b-a259-0e7d1f0583e5
-- title:
--   Eqs. (E48) and (E50): average purity and Rényi-2 bound for particle-reduced uniformly random Fock states
-- statement:
--   Let $m\ge1$, $0\le q\le n$, $a=\frac{m+1}2$, and for $\mathbf n\in\mathcal S_{m,n}$ let $\rho_q(\mathbf n)=\operatorname{Tr}_{n-q}|\mathbf n\rangle\langle\mathbf n|$ be the $q$-particle reduced state (Eq. (E46)). Then
--
--   (E48) $\displaystyle\mathbb E_{\mathbf n\sim\mathcal U_{m,n}}\operatorname{Tr}[\rho_q(\mathbf n)^2]=\frac1{\binom nq}\frac{(a)_n}{(a)_q(a)_{n-q}}$, and
--
--   (E50) $\displaystyle\mathbb E_{\mathbf n\sim\mathcal U_{m,n}}S_2(\rho_q(\mathbf n))\ge-\log\Big[\frac1{\binom nq}\frac{(a)_n}{(a)_q(a)_{n-q}}\Big]$, with $S_2(\rho)=-\log\operatorname{Tr}\rho^2$ (natural log).
--
--   Differences from the source:
--   - reading: Tr_q|n⟩⟨n| in (E47)–(E50) (q particles traced out) → Tr_{n−q}|n⟩⟨n| (the q-particle reduced state, as in (24) and (E46)); reason: the page writes Tr_q and speaks of "tracing out q particles", but (E47) equates Tr[(Tr_q|n⟩⟨n|)²] with Tr[S_q|n⟩⟨n|^{⊗2}], which (24) and (E46) give as the purity of ρ_q = Tr_{n−q}(ρ); for the pure state |n⟩ both reduced states have the same nonzero spectrum, so purity and S_2 agree, and the right side is symmetric under q ↔ n − q
--   - encoding: E_{n∼U_{m,n}} → |S_{m,n}|⁻¹ Σ_{n∈S_{m,n}}; reason: Eq. (11)
-- source:
--   arXiv:2604.15258v2, Eqs. (E48) and (E50), p. 53

import Mathlib
import Definitions.hex_20.hex_4d.Def_PhotonicLXEB_fockVec
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch
import Definitions.hex_cb.hex_94.Def_PhotonicLXEB_renyi2
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal

open Matrix ArgmaxDeFinetti.Supplement

namespace PhotonicLXEB

/-- **Eqs. (E48) and (E50)**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Appendix E 3, p. 53. For a uniformly random Fock state `|n⟩`, `n ∼ U_{m,n}`, and `0 ≤ q ≤ n`, with
`ρ_q = Tr_{n−q}|n⟩⟨n|` the `q`-particle reduced state (Eq. (E46)) and `a = (m+1)/2`:
(E48) the average purity is `E_n Tr[ρ_q²] = (1/C(n, q)) (a)_n / ((a)_q (a)_{n−q})`;
(E50) the average Rényi-2 entropy satisfies `E_n S_2(ρ_q) ≥ −log[(1/C(n, q)) (a)_n / ((a)_q (a)_{n−q})]`. -/
theorem eq_E48_E50 (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n) :
    ((occPatterns m n).card : ℂ)⁻¹ *
        ∑ v ∈ occPatterns m n,
          (marginal q (fockProj (n := n) v) * marginal q (fockProj (n := n) v)).trace =
      (((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q)) : ℝ) : ℂ) ∧
    -Real.log ((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q))) ≤
      ((occPatterns m n).card : ℝ)⁻¹ *
        ∑ v ∈ occPatterns m n, renyi2 (marginal q (fockProj (n := n) v)) := by sorry

end PhotonicLXEB

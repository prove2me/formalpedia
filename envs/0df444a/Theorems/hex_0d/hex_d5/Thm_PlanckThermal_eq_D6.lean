-- Prove2me | Theorems.hex_0d.hex_d5.Thm_PlanckThermal_eq_D6
-- name    : PlanckThermal.eq_D6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:52.496649+00:00
-- url     : https://prove2.me/theorems/0dd5324b-c6b0-5fe3-b17d-e3d9cb041068
-- title:
--   Eq. (D.6) — large-gap chain $\tilde\chi\ge(2p_0-1)/(\beta\Delta)\ge(2p_0-1)/\ln\frac{(d-1)p_0}{1-p_0}$ (two links for $p_0\ge1/2$)
-- statement:
--   Let $H=\sum_iE_i|i\rangle\langle i|$ be Hermitian on $\mathbb C^d$ with smallest eigenvalue $E_0$, next eigenvalue $E_1$ and gap $\Delta=E_1-E_0>0$, $\beta>0$, and $p_k=e^{-\beta E_k}/\sum_je^{-\beta E_j}$ the populations of $\omega=\omega(\beta,H)$. Then
--
--   $$
--   \frac14\frac{4(p_0-p_1)^2}{(\ln p_0-\ln p_1)^2(p_0+p_1)}\ge\frac{(p_0-p_1)^2}{(\ln p_0-\ln p_1)^2},\qquad\frac{(2p_0-1)^2}{(\beta\Delta)^2}\ge\frac{(2p_0-1)^2}{\big(\ln p_0-\ln(1-p_0)+\ln(d-1)\big)^2},
--   $$
--
--   $\tilde\chi(\omega)^2\ge(p_0-p_1)^2/(\ln p_0-\ln p_1)^2$ and $\tilde\chi(\omega)\ge(2p_0-1)/(\beta\Delta)$; and for very pure states, $p_0\ge1/2$, also
--
--   $$
--   \frac{(p_0-p_1)^2}{(\ln p_0-\ln p_1)^2}\ge\frac{(2p_0-1)^2}{(\beta\Delta)^2}\qquad\text{and}\qquad\frac{2p_0-1}{\beta\Delta}\ge\frac{2p_0-1}{\ln\big((d-1)p_0/(1-p_0)\big)},
--   $$
--
--   so that for $p_0\ge1/2$ the whole chain of (D.6) holds.
--
--   In the low-temperature regime this gives $\tau\gtrsim\hbar/\Delta$.
--
--   Differences from the source:
--   - reading: the chain "for large gaps/very pure states" → hypothesis $\Delta>0$ throughout, and $p_0\ge1/2$ on exactly the two links that need it ($(p_0-p_1)^2/(\ln p_0-\ln p_1)^2\ge(2p_0-1)^2/(\beta\Delta)^2$ and $(2p_0-1)/(\beta\Delta)\ge(2p_0-1)/\ln((d-1)p_0/(1-p_0))$); reason: both links fail for $p_0<1/2$: $d=3$, $p=(0.34,0.33,0.33)$ gives $(p_0-p_1)^2=10^{-4}<(2p_0-1)^2=0.1024$, and $p=(0.4,0.35,0.25)$ gives $-0.695<-1.498$ reversed in the last link. The other links, the bound on $\tilde\chi^2$ and $\tilde\chi\ge(2p_0-1)/(\beta\Delta)$ hold for every gapped $H$ and are stated without it. $\Delta>0$ is needed for the quotients. The main text states the bound "for $\beta\Delta\gg1$"
--   - encoding: $\sum_{\text{couples}}$ on the left of (D.6) → the single couple $\{0,1\}$, together with the bound $\tilde\chi^2\ge(p_0-p_1)^2/(\ln p_0-\ln p_1)^2$; reason: the chain is applied with the couple of the two lowest levels; the bound on $\tilde\chi^2$ is (D.5) for that couple followed by the first link
--   - encoding: ground and first excited energies → indices $i_0\neq i_1$ with $E_{i_0}=\min_jE_j$, $E_{i_1}=\min_{j\neq i_0}E_j$; reason: the two smallest eigenvalues counted with multiplicity
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (D.6), p. SM 8 (PDF p. 15)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (D.6)** (large-gap chain, p. SM 8). Let `H = Σᵢ Eᵢ |i⟩⟨i|` be Hermitian on a space of
dimension `d`, `E₀ = E_{i₀}` its smallest and `E₁ = E_{i₁}` its next eigenvalue (`i₁ ≠ i₀`), with gap
`∆ = E₁ − E₀ > 0`; `β > 0`; `pₖ = e^{−βEₖ}/Σⱼ e^{−βEⱼ}` the populations of `ω = ω(β, H)`. Then
`(1/4)·4(p₀ − p₁)²/((ln p₀ − ln p₁)²(p₀ + p₁)) ≥ (p₀ − p₁)²/(ln p₀ − ln p₁)²`,
`(p₀ − p₁)²/(ln p₀ − ln p₁)² ≥ (2p₀ − 1)²/(β∆)²` when `p₀ ≥ 1/2` (very pure states),
`(2p₀ − 1)²/(β∆)² ≥ (2p₀ − 1)²/(ln p₀ − ln(1 − p₀) + ln(d − 1))²`,
`χ̃(ω)² ≥ (p₀ − p₁)²/(ln p₀ − ln p₁)²`, `χ̃(ω) ≥ (2p₀ − 1)/(β∆)`, and
`(2p₀ − 1)/(β∆) ≥ (2p₀ − 1)/ln((d − 1)p₀/(1 − p₀))` when `p₀ ≥ 1/2`. The two links marked
`p₀ ≥ 1/2` fail for `p₀ < 1/2`; the others hold for every gapped `H`. -/
theorem eq_D6 {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β) (H : Matrix d d ℂ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (hH : H = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ) (i₀ i₁ : d) (hi : i₀ ≠ i₁)
    (h0 : ∀ j, E i₀ ≤ E j) (h1 : ∀ j, j ≠ i₀ → E i₁ ≤ E j) (hgap : 0 < E i₁ - E i₀) :
    let Z := ∑ j, Real.exp (-β * E j)
    let p₀ := Real.exp (-β * E i₀) / Z
    let p₁ := Real.exp (-β * E i₁) / Z
    let Δ := E i₁ - E i₀
    let D : ℝ := (Fintype.card d : ℝ) - 1
    (p₀ - p₁) ^ 2 / (Real.log p₀ - Real.log p₁) ^ 2 ≤ pairTerm p₀ p₁ ∧
    (1 / 2 ≤ p₀ →
      (2 * p₀ - 1) ^ 2 / (β * Δ) ^ 2 ≤ (p₀ - p₁) ^ 2 / (Real.log p₀ - Real.log p₁) ^ 2) ∧
    (2 * p₀ - 1) ^ 2 / (Real.log p₀ - Real.log (1 - p₀) + Real.log D) ^ 2 ≤
      (2 * p₀ - 1) ^ 2 / (β * Δ) ^ 2 ∧
    (p₀ - p₁) ^ 2 / (Real.log p₀ - Real.log p₁) ^ 2 ≤ chiTildeRho (gibbs β H) ^ 2 ∧
    (2 * p₀ - 1) / (β * Δ) ≤ chiTildeRho (gibbs β H) ∧
    (1 / 2 ≤ p₀ →
      (2 * p₀ - 1) / Real.log (D * p₀ / (1 - p₀)) ≤ (2 * p₀ - 1) / (β * Δ)) := by sorry

end PlanckThermal

-- Prove2me | Theorems.hex_0d.hex_4c.Thm_LeftoverQKD_theorem_2
-- name    : LeftoverQKD.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:14.955479+00:00
-- url     : https://prove2.me/theorems/0d4c3e3a-779e-5e8b-8b1e-d18b8a9d5615
-- title:
--   Theorem 2 — finite-key security of BB84: criterion (8) on $\varepsilon_{\mathrm{cor}}(t)+\varepsilon_{\mathrm{pe}}(\nu)+\sqrt{2^{\ell-H_*(\nu,t)}/3}$ gives an $\varepsilon_{\mathrm{tot}}$-secure key
-- statement:
--   Fix the round counts $m=k+n$, the test threshold $Q_{\mathrm{tol}}$, the error-correction leakage $\mathrm{leak}_{\mathrm{ec}}$, the key length $\ell$ and a 2\*-universal family $\{h_s:\{0,1\}^n\to\mathcal Z\}_{s\in\mathcal S}$ with $|\mathcal Z|=2^\ell$ and uniform seed. Over the interface of the [TL17] protocol with ideal BB84 measurements (as in Proposition 11): the sampling model, the branch $\sigma_{XE\wedge\mathrm{pe}}$ satisfying the entropic uncertainty relation, a syndrome register with at most $2^{\mathrm{leak}_{\mathrm{ec}}}$ values and, for every verification length $t\in\mathbb N$, a tag register with $2^t$ values, the state $\sigma'_t$ after error correction and verification, its accepted branch $\sigma'_{t,\wedge\mathrm{pass}}$ and a correctness error $p_{\mathrm{cor}}(t)\le\varepsilon_{\mathrm{cor}}(t)=2^{-t}$ ([TL17, Theorem 2]). If (8)
--   $$\inf\Big\{2^{-t}+\varepsilon_{\mathrm{pe}}(\nu)+\sqrt{2^{\ell-H_*(\nu,t)}/3}\ :\ 0<\nu<\tfrac12-Q_{\mathrm{tol}},\ t\in\mathbb N\Big\}\le\varepsilon_{\mathrm{tot}},\qquad H_*(\nu,t)=n[1-h(Q_{\mathrm{tol}}+\nu)]-\mathrm{leak}_{\mathrm{ec}}-t,$$
--   then for some verification length $t$ the final key is $\varepsilon_{\mathrm{tot}}$-secure: $p_{\mathrm{cor}}(t)+\Delta(\sigma'_{t,\wedge\mathrm{pass}},\mathcal H)\le\varepsilon_{\mathrm{tot}}$, where $\Delta$ is the seed-including secrecy (1) of the accepted branch, not divided by $\Pr[\mathrm{pass}]$.
--
--   Differences from the source:
--   - reading: 'Under the protocol assumptions of [TL17], specialised to ideal BB84 measurements' → the explicit interface of Proposition 11 for every $t$ (sampling model, EUR hypothesis [TL17, Cor. 5], classical syndrome and tag registers, accepted branches) and a correctness error $p_{\mathrm{cor}}(t)\le2^{-t}$ as a hypothesis ([TL17, Theorem 2]); reason: the paper does not reproduce the protocol (p. 22); these are the facts its proof imports from [TL17] about the physical model
--   - reading: 'an $\varepsilon_{\mathrm{tot}}$-secure final key of length $\ell$ can be extracted' → $\exists t,\ p_{\mathrm{cor}}(t)+\Delta(\sigma'_{t,\wedge\mathrm{pass}},\mathcal H)\le\varepsilon_{\mathrm{tot}}$ with $|\mathcal Z|=2^\ell$; reason: [TL17, Lemma 1], cited in the proof (p. 23), reduces $\varepsilon_{\mathrm{tot}}$-security to correctness plus secrecy, and the proof chooses the verification length $t$ attaining the infimum (p. 24)
--   - encoding: the infimum in (8) of real numbers → an infimum in $[0,\infty]$; reason: all terms are nonnegative; an empty range of $\nu$ ($Q_{\mathrm{tol}}\ge\tfrac12$) gives $+\infty$, so (8) is never satisfied vacuously
--   - generalization: $t\in\mathbb N$ → $t\in\mathbb N$ including $t=0$; reason: a larger index set only lowers the infimum in (8), so the hypothesis is weaker and the Lean statement specializes to the source
--   - generalization: round counts $m=k+n$ (the rates $\frac1k\sum$, $\frac1n\sum$ are undefined at $k=0$ or $n=0$) → every $k,n\in\mathbb N$, rounds `Fin (k + n)`, with Lean's $x/0=0$ at $k=0$ or $n=0$; reason: the Lean statement covers the source's case $k,n\ge1$ verbatim and adds the degenerate cases, where the same event predicate is used throughout
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Theorem 2, p. 5

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Theorem 2** (Finite-key security; arXiv:2609.38306v1, p. 5, restated as (B1), p. 22), over
the interface of the [TL17] protocol with ideal BB84 measurements. Fix the round counts `k, n`
(`m = k + n`), the threshold `Q_tol`, the error-correction leakage `leak_ec`, the key length `ℓ`
and a 2\*-universal family `{h_s : {0,1}^n → Z}_{s ∈ S}` with `|Z| = 2^ℓ` (uniform seed). Data as
in Proposition 11: the sampling model `P`, the branch `σ_{XE∧pe}` with the entropic uncertainty
relation, a syndrome register `C` with `|C| ≤ 2^{leak_ec}`, and, for every verification length
`t ∈ ℕ`, a tag register of `2^t` values, the state `σ'_t` after error correction and verification,
its accepted branch `σ'_{t,∧pass}` and the correctness error `p_cor(t) ≤ ε_cor(t) = 2^{−t}`
([TL17, Theorem 2]). If (8)
`inf{2^{−t} + ε_pe(ν) + √(2^{ℓ − H_*(ν,t)}/3) : 0 < ν < ½ − Q_tol, t ∈ ℕ} ≤ ε_tot`
(infimum in `ℝ≥0∞`, `+∞` when the range of `ν` is empty), then for some verification length `t`
the key is `ε_tot`-secure: `p_cor(t) + Δ(σ'_{t,∧pass}, H) ≤ ε_tot`, where `Δ` is the
seed-including secrecy (1) of the accepted branch, not divided by `Pr[pass]`. -/
theorem theorem_2 (k n ℓ : ℕ) (Qtol leak εtot : ℝ) {E C S Z : Type} [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C] [Fintype S] [Nonempty S] [Fintype Z] [DecidableEq Z]
    [Nonempty Z]
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (σ : (Fin n → Bool) → Matrix E E ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hσtr : (cqOp σ).trace.re = (peProb Qtol P).toReal) (hEUR : EURHolds Qtol P σ)
    (hC : (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ leak)
    (σ' : (t : ℕ) → (Fin n → Bool) → C → Fin (2 ^ t) → Matrix E E ℂ)
    (σpass : (t : ℕ) → (Fin n → Bool) → Matrix (E × C × Fin (2 ^ t)) (E × C × Fin (2 ^ t)) ℂ)
    (hEC : ∀ t, IsECVerification σ (σ' t) (σpass t))
    (pcor : ℕ → ℝ) (hcor : ∀ t, pcor t ≤ ((2 : ℝ) ^ t)⁻¹)
    (h : S → (Fin n → Bool) → Z) (hH : IsTwoStarUniversal h) (hZ : Fintype.card Z = 2 ^ ℓ)
    (h8 : (⨅ (ν : ℝ) (_ : 0 < ν ∧ ν < 1 / 2 - Qtol) (t : ℕ),
        ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) + epsPe k n Qtol ν +
          ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) - hStar n Qtol leak ν t) / 3))) ≤
        ENNReal.ofReal εtot) :
    ∃ t : ℕ, pcor t + secrecy (σpass t) h ≤ εtot := by sorry

end LeftoverQKD

-- Prove2me | Theorems.hex_25.hex_65.Thm_UnivCQCoding_theorem_3
-- name    : UnivCQCoding.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:58.410821+00:00
-- url     : https://prove2.me/theorems/2565cba5-d574-5164-bbcb-b5c179fc6455
-- title:
--   Theorem 3 — no θ-independent code attains the channel-aware exponent: $\liminf-\frac1n\log\max_\theta P_e^n(W_\theta)\le D(t\|p)<E_{\rm aware}(R)$
-- statement:
--   **Theorem 3** (No universal attainment of the optimal channel-aware reliability). Fix $0<p<1/2$ and the phase-rotated qubit channels $W_\theta(\pm)=U_\theta|\psi_\pm\rangle\langle\psi_\pm|U_\theta^\dagger$, $|\psi_\pm\rangle=\sqrt{1-p}|0\rangle\pm\sqrt p|1\rangle$, $U_\theta=\mathrm{diag}(1,e^{i\theta})$. For every $0<R<h(p)$, let $t\in(0,p)$ satisfy $h(t)=R$. Every rate-$R$ code sequence independent of $\theta$ obeys
--
--   $$\liminf_{n\to\infty}-\frac1n\log\max_{\theta\in[0,2\pi]}P_e^n(W_\theta)\ \le\ D(t\|p)\ <\ E_{\rm aware}(R).$$
--
--   A code sequence is, for every $n$, a list of $M_n$ words in $\{+,-\}^n$ and a POVM $\{\Lambda_m\}$ on $(\mathbb C^2)^{\otimes n}$, none depending on $\theta$, with $n^{-1}\log M_n\to R$; $P_e^n(W_\theta)$ is the average error (8). $E_{\rm aware}(R)$ is the supremum of $\liminf_n-\frac1n\log P_e^n(W_\theta)$ over rate-$R$ sequences of codes with distinct words that may depend on $\theta$; the second inequality is claimed for the channel $W_{\theta_0}$ of every $\theta_0\in[0,2\pi]$.
--
--   Differences from the source:
--   - generalization: a length-$n$ code consists of $M_n$ distinct words (p. 7) → the codewords of the $\theta$-independent sequence are any list (repetitions allowed); reason: the first inequality is a converse, so it covers more codes; distinct-word codes are a special case. $E_{\rm aware}$ keeps the distinct-word codes
--   - encoding: $\max_{\theta\in[0,2\pi]}$ → supremum over $\theta\in[0,2\pi]$; reason: $P_e^n(W_\theta)$ is continuous in $\theta$ on a compact interval, so the supremum is the maximum
--   - encoding: $E_{\rm aware}(R)$, independent of $\theta$ (p. 7) → `Eaware p θ₀ R` for every $\theta_0\in[0,2\pi]$; reason: the paper states the value is the same for every $\theta$; claiming the inequality for each $\theta_0$ covers its statement
--   - encoding: error (8) with $U_\theta^{\otimes n}\rho_{x^n(m)}(U_\theta^\dagger)^{\otimes n}$ → average error of the memoryless channel $W_\theta$; reason: $U_\theta^{\otimes n}(\otimes_i\rho_{x_i})(U_\theta^\dagger)^{\otimes n}=\otimes_iU_\theta\rho_{x_i}U_\theta^\dagger$; same operator
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Theorem 3, p. 7

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_22.hex_51.Def_UnivCQCoding_PhaseQubit

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Theorem 3** (No universal attainment of the optimal channel-aware reliability;
arXiv:2610.01941v1, Theorem 3, p. 7). Fix `0 < p < 1/2` and the phase-rotated qubit channels
`W_θ(±) = U_θ |ψ_±⟩⟨ψ_±| U_θ^†`, `|ψ_±⟩ = √(1−p)|0⟩ ± √p|1⟩`, `U_θ = diag(1, e^{iθ})`. For every
`0 < R < h(p)`, let `t ∈ (0, p)` satisfy `h(t) = R`. Every rate-`R` code sequence independent of
`θ` obeys
`liminf_n −(1/n) log max_{θ∈[0,2π]} P_e^n(W_θ) ≤ D(t‖p) < E_aware(R)`.

A code sequence is, for every `n`, a list of `Mₙ` words in `{+,−}ⁿ` (`Bool`, `true = +`) and a
POVM `{Λₘ}` on `(ℂ²)^{⊗n}`, none depending on `θ`; rate `R` means `n⁻¹ log Mₙ → R`. Error
exponents are in `EReal` with `−log 0 = +∞`; `max_θ` is the supremum over `θ ∈ [0, 2π]`.
`E_aware(R)` (`Eaware p θ₀ R`) is the operational channel-aware optimum for `W_{θ₀}`; the second
inequality is stated for every `θ₀ ∈ [0, 2π]`. -/
theorem theorem_3 (p R t : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRh : R < Real.binEntropy p)
    (ht0 : 0 < t) (htp : t < p) (hth : Real.binEntropy t = R)
    (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : ∀ n, IsPOVM (dec n))
    (hrate : Filter.Tendsto (fun n : ℕ => Real.log (M n) / n) Filter.atTop (nhds R)) :
    Filter.liminf (fun n => errExp n
        (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
          errProb (phaseChannel p θ) (word n) (dec n))) Filter.atTop
        ≤ ((binKL t p : ℝ) : EReal) ∧
      ∀ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ((binKL t p : ℝ) : EReal) < Eaware p θ₀ R := by sorry

end UnivCQCoding

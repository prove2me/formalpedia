-- Prove2me | Theorems.hex_1d.hex_35.Thm_UnivCQCoding_corollary_5
-- name    : UnivCQCoding.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:55.648092+00:00
-- url     : https://prove2.me/theorems/1d35baae-4995-522f-8e7e-9dc789885821
-- title:
--   Corollary 5 — some fixed phase θ* misses the channel-aware exponent
-- statement:
--   **Corollary 5** (No attainment on every fixed phase). Under the assumptions of Theorem 3 ($0<p<1/2$, $0<R<h(p)$, a $\theta$-independent code sequence of rate $R$),
--
--   $$\exists\theta^*\in[0,2\pi]:\ \liminf_{n\to\infty}-\frac1n\log P_e^n(W_{\theta^*})<E_{\rm aware}(R).$$
--
--   $\theta^*$ may depend on the code sequence and $R$, but not on $n$; $E_{\rm aware}(R)$ is the channel-aware optimum for $W_{\theta^*}$.
--
--   Differences from the source:
--   - generalization: codes of $M_n$ distinct words (p. 7) → the $\theta$-independent sequence is any list of words; reason: converse over more codes; $E_{\rm aware}$ keeps distinct words
--   - encoding: $E_{\rm aware}(R)$ → `Eaware p θ* R`; reason: the paper states $E_{\rm aware}$ does not depend on $\theta$
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Corollary 5, p. 8

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_22.hex_51.Def_UnivCQCoding_PhaseQubit

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Corollary 5** (No attainment on every fixed phase; arXiv:2610.01941v1, Corollary 5, p. 8).
Under the assumptions of Theorem 3 (`0 < p < 1/2`, `0 < R < h(p)`, a `θ`-independent code
sequence of rate `R`), there is a phase `θ* ∈ [0, 2π]` with
`liminf_n −(1/n) log P_e^n(W_{θ*}) < E_aware(R)`.

`θ*` is chosen after the code sequence (it may depend on it and on `R`), not on `n`.
`E_aware(R)` is `Eaware p θ* R`, the channel-aware optimum for `W_{θ*}`. -/
theorem corollary_5 (p R : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRh : R < Real.binEntropy p)
    (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : ∀ n, IsPOVM (dec n))
    (hrate : Filter.Tendsto (fun n : ℕ => Real.log (M n) / n) Filter.atTop (nhds R)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Filter.liminf (fun n => errExp n (errProb (phaseChannel p θ) (word n) (dec n)))
        Filter.atTop < Eaware p θ R := by sorry

end UnivCQCoding

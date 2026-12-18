-- Prove2me | Theorems.hex_0e.hex_1e.Thm_LeftoverQKD_proposition_10
-- name    : LeftoverQKD.proposition_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:16.047767+00:00
-- url     : https://prove2.me/theorems/0e1e9db6-59f2-5ce8-b599-e10b122fc7a3
-- title:
--   Proposition 10 — $H^{\sqrt{\varepsilon_{\mathrm{pe}}(\nu)}}_{\max}(X|Y\wedge\mathrm{pe})_\sigma\le n\,h(Q_{\mathrm{tol}}+\nu)$ in the classical sampling model
-- statement:
--   In the classical sampling model of the [TL17] protocol — Alice's and Bob's outcomes on $m=k+n$ rounds with an arbitrary joint law, the test set $\Pi$ a uniform $k$-subset independent of them, $\mathrm{pe}$ the event that the test error rate is below $Q_{\mathrm{tol}}$, $X,Y$ the key-round strings and $\sigma_{XY\wedge\mathrm{pe}}$ the classical accepted branch — for every $\nu\in(0,\tfrac12-Q_{\mathrm{tol}})$ with $\varepsilon_{\mathrm{pe}}(\nu)<\Pr[\mathrm{pe}]_\sigma$, (B4)
--   $$H^{\sqrt{\varepsilon_{\mathrm{pe}}(\nu)}}_{\max}(X|Y\wedge\mathrm{pe})_\sigma\le n\,h(Q_{\mathrm{tol}}+\nu),$$
--   with $h$ the binary entropy (base two).
--
--   Differences from the source:
--   - reading: 'the state after measurement and parameter estimation' of the [TL17] protocol → the classical sampling model: an arbitrary law `P` of Alice's and Bob's outcomes, an independent uniform test set, $\sigma_{XY\wedge\mathrm{pe}}$ diagonal with entries $\Pr[\mathrm{pe}\wedge X=x\wedge Y=y]$; reason: the paper does not reproduce the protocol; its proof uses only that the disagreement pattern is independent of $\Pi$ and no assumption on the law of the outcomes (p. 23)
--   - reading: $H^\varepsilon_{\max}$ (not defined in the paper) → the [TL17]/[Tom16] convention: $H_{\max}(A|B)_\rho=\sup_{\sigma_B}\log_2\|\sqrt\rho\sqrt{I_A\otimes\sigma_B}\|_1^2$, smoothed by an infimum over subnormalised $\rho'$ with $P(\rho,\rho')\le\varepsilon$; reason: App. A.1 states the conventions are consistent with [TL17]; p. 23 says 'the smoothing takes an infimum'
--   - encoding: real $\varepsilon_{\mathrm{pe}}$, $\Pr[\mathrm{pe}]$ and $H_{\max}$ → probabilities in $[0,\infty]$, $H^\varepsilon_{\max}$ in `EReal`, smoothing radius `√(epsPe).toReal`; reason: the probabilities are finite, so `toReal` is exact; $H_{\max}$ may be $-\infty$ for the zero operator
--   - generalization: round counts $m=k+n$ (the rates $\frac1k\sum$, $\frac1n\sum$ are undefined at $k=0$ or $n=0$) → every $k,n\in\mathbb N$, rounds `Fin (k + n)`, with Lean's $x/0=0$ at $k=0$ or $n=0$; reason: the Lean statement covers the source's case $k,n\ge1$ verbatim and adds the degenerate cases, where the same event predicate is used throughout
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Proposition 10, p. 23

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol

open scoped ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Proposition 10** (arXiv:2609.38306v1, p. 23), in the classical sampling model of the [TL17]
protocol: Alice's and Bob's outcomes `(A, B)` on `m = k + n` rounds have an arbitrary joint law `P`,
the test set `Π` is a uniform `k`-subset independent of them, `pe` is the event that the test error
rate is `< Q_tol`, and `σ_{XY∧pe}` is the classical branch on the key-round strings `X`, `Y`. For
every `ν ∈ (0, ½ − Q_tol)` with `ε_pe(ν) < Pr[pe]_σ`:
`H^{√ε_pe(ν)}_max(X|Y ∧ pe)_σ ≤ n h(Q_tol + ν)` (B4), `h` the binary entropy (base two). -/
theorem proposition_10 (k n : ℕ) (Qtol : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1 / 2 - Qtol) (hpe : epsPe k n Qtol ν < peProb Qtol P) :
    smoothHmax (Real.sqrt (epsPe k n Qtol ν).toReal) (peState Qtol P) ≤
      (((n : ℝ) * WildeQIT.binaryEntropy (Qtol + ν) : ℝ) : EReal) := by sorry

end LeftoverQKD

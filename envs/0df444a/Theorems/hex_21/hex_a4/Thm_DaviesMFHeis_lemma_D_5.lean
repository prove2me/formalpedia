-- Prove2me | Theorems.hex_21.hex_a4.Thm_DaviesMFHeis_lemma_D_5
-- name    : DaviesMFHeis.lemma_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:38.691973+00:00
-- url     : https://prove2.me/theorems/21a41393-c0da-511a-a53f-aabe71970169
-- title:
--   Lemma D.5 — $\dim\Pi_s\sim n^{1/2}(x_s+n^{-1})^2(1-x_s^2+4n^{-1})^{-1/2}e^{nH_b((1+x_s)/2)}$
-- statement:
--   **Lemma D.5.** There are constants $0<c\le C$, independent of $s$ and $n$, such that for every $n\ge2$ and every spin $s\in\mathcal S$, with $x_s=2s/n$,
--
--   $$c\,G_n(x_s)\ \le\ \dim\Pi_s\ \le\ C\,G_n(x_s),\qquad G_n(x)=\frac{n^{1/2}(x+n^{-1})^2}{(1-x^2+4n^{-1})^{1/2}}\exp\Big\{nH_b\Big(\frac{1+x}2\Big)\Big\},$$
--
--   where $H_b(p)=-p\ln p-(1-p)\ln(1-p)$ and $\dim\Pi_s=\mathrm{Tr}\,\Pi_s$.
--
--   It is the non-asymptotic Stirling estimate behind Lemma D.4.
--
--   Differences from the source: none.
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.5, p. 39

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma D.5** (p. 39). There are constants `0 < c ≤ C` (independent of `s` and `n`) such that for
all `n ≥ 2` and `s ∈ S`, with `x_s = 2s/n`,
`dim Π_s ∼ n^{1/2} (x_s + n^{−1})² (1 − x_s² + 4n^{−1})^{−1/2} exp{n H_b((1 + x_s)/2)}`. -/
theorem lemma_D_5 :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → ∀ s ∈ spins n,
      c * (Real.sqrt n * (2 * s / n + 1 / n) ^ 2 / Real.sqrt (1 - (2 * s / n) ^ 2 + 4 / n) *
          Real.exp (n * Real.binEntropy ((1 + 2 * s / n) / 2))) ≤ (trace (Pi n s)).re ∧
      (trace (Pi n s)).re ≤
        C * (Real.sqrt n * (2 * s / n + 1 / n) ^ 2 / Real.sqrt (1 - (2 * s / n) ^ 2 + 4 / n) *
          Real.exp (n * Real.binEntropy ((1 + 2 * s / n) / 2))) := by sorry

end DaviesMFHeis

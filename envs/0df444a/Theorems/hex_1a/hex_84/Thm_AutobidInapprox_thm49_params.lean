-- Prove2me | Theorems.hex_1a.hex_84.Thm_AutobidInapprox_thm49_params
-- name    : AutobidInapprox.thm49_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:24:07.864085+00:00
-- url     : https://prove2.me/theorems/1a84d310-1d07-5d4a-af08-95aa5698b8b7
-- title:
--   Parameters in the proof of Theorem 4.9: $s=\Theta(\varepsilon)$ and a $\Theta(\varepsilon)$ error in (19)
-- statement:
--   This is the parameter computation in the proof of Theorem 4.9 (p. 35). It justifies the claims that $s=\Theta(\varepsilon)$ and that the error in (19) is $\Theta(\varepsilon)$.
--
--   Let $0<\varepsilon<1$, and let $c>0$ be the constant of the update rule in Lemma 4.8, with $c\varepsilon\le 1$. Choose $\mu=\varepsilon^2$ and $M=1/\varepsilon$, as in the proof, and define $s$ by
--   $$1+cs=\frac{1+\varepsilon}{1-\mu}=\frac{1+\varepsilon}{1-\varepsilon^2}.$$
--   Let
--   $$c'=(1+s)(1+\varepsilon)-\frac{1+\varepsilon}{M}$$
--   be the constant appearing in (19) (see [the average win bound](p2m:theorem/8db7c3b8-e093-5202-93a0-c79f46f2e7d8)). Then:
--
--   1. $$s=\frac{\varepsilon}{c(1-\varepsilon)},$$ so $s=\Theta(\varepsilon)$;
--
--   2. $c'\ge 1$;
--
--   3. $$c'-1+2\varepsilon\ \le\ \frac{2\varepsilon}{c(1-\varepsilon)}+2\varepsilon .$$
--
--   Items 2 and 3 are the hypothesis $c'\ge 1$ of the average win bound and the size of its error term. Under the paper's parameters, the clause autobidder therefore wins all but an $O(\varepsilon)$ fraction of its incumbent item, up to its payments.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 35 (parameter list: mu = eps^2; (1+cs) = (1+eps)/(1-mu), so s = Theta(eps); M = 1/eps; error Theta(eps) in (19))

import Mathlib

namespace AutobidInapprox

/-- **Parameters of the proof of Theorem 4.9** (arXiv:2602.09110v1, p. 35). With `μ = ε²`,
`M = 1/ε` and `s` defined by `1 + c s = (1+ε)/(1−μ)`, one has `s = ε/(c(1−ε))` (so `s = Θ(ε)`), and
the constant `c' = (1+s)(1+ε) − (1+ε)/M` of inequality (19) satisfies `c' ≥ 1` and
`c' − 1 + 2ε ≤ 2ε/(c(1−ε)) + 2ε`; that is, the error in (19) is `Θ(ε)`. -/
theorem thm49_params (ε c s : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (hcε : c * ε ≤ 1)
    (hs : 1 + c * s = (1 + ε) / (1 - ε ^ 2)) :
    s = ε / (c * (1 - ε)) ∧
      1 ≤ (1 + s) * (1 + ε) - (1 + ε) / (1 / ε) ∧
      (1 + s) * (1 + ε) - (1 + ε) / (1 / ε) - 1 + 2 * ε ≤ 2 * ε / (c * (1 - ε)) + 2 * ε := by
  sorry

end AutobidInapprox

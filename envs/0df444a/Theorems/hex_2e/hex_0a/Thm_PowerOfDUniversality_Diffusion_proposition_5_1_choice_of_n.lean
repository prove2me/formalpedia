-- Prove2me | Theorems.hex_2e.hex_0a.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_choice_of_n
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_choice_of_n
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:14:55.742375+00:00
-- url     : https://prove2.me/theorems/2e0a46e8-9de5-5364-afaf-175e883df961
-- title:
--   Proof of Proposition 5.1, Claim (iii): $n(N)=N\log N/d(N)$ gives $n/\sqrt N\to0$ and $\sqrt N(1-n/N)^{d}\to0$
-- statement:
--   Let $d:\mathbb N\to\mathbb N$ be the number of sampled servers in the JSQ$(d(N))$ scheme, and assume
--
--   $$\frac{d(N)}{\sqrt N\,\log N}\longrightarrow\infty\qquad(N\to\infty).$$
--
--   Define $n(N)=\dfrac{N\log N}{d(N)}$. Then
--
--   1. $\dfrac{n(N)}{\sqrt N}\to 0$, and
--   2. $\sqrt N\left(1-\dfrac{n(N)}{N}\right)^{d(N)}\to 0$ as $N\to\infty$.
--
--   These are the two asymptotic facts about the auxiliary sequence $n(N)$ used in Claim (iii) of the proof of Proposition 5.1. The first places the JSQ$(n(N),d(N))$ scheme in a class CJSQ$(n(N))$ with $n(N)=o(\sqrt N)$, which has the JSQ diffusion limit. The second bounds the expected number of differing assignment decisions between JSQ$(d(N))$ and JSQ$(n(N),d(N))$ on a finite horizon, measured on the diffusion scale $\sqrt N$, through Proposition 3.6.
--
--   **Formalization Note** $n(N)$ is the real number $N\log N/d(N)$ (Lean's division by $0$ gives $0$ when $d(N)=0$; this affects only finitely many $N$).
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (iii): choice n(N) = N log(N)/d(N) and the display following (5.1)

import Mathlib

open Filter Topology

namespace PowerOfDUniversality.Diffusion

/-- **The choice `n(N) = N log N / d(N)` in the proof of Proposition 5.1** (Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32, Claim (iii) and the display after (5.1)).
If `d(N)/(√N log N) → ∞`, then `n(N) = N log N / d(N)` satisfies `n(N)/√N → 0` and
`√N (1 − n(N)/N)^{d(N)} → 0`. -/
theorem proposition_5_1_choice_of_n (d : ℕ → ℕ)
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt N * Real.log N)) atTop atTop) :
    Tendsto (fun N : ℕ => ((N : ℝ) * Real.log N / d N) / Real.sqrt N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Real.sqrt N * (1 - ((N : ℝ) * Real.log N / d N) / N) ^ d N)
      atTop (𝓝 0) := by sorry

end PowerOfDUniversality.Diffusion

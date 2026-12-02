-- Prove2me | Theorems.hex_05.hex_64.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_hw_shift
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_hw_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:46:02.519149+00:00
-- url     : https://prove2.me/theorems/056471d9-6f60-5c1d-863c-c7b1df0ea5bf
-- title:
--   Claim (i) of Proposition 5.1: $(N-n(N)-\lambda(N))/\sqrt{N-n(N)}\to\beta$
-- statement:
--   Let $\lambda(N)$ be the arrival rates of a sequence of systems with $N$ servers in the Halfin–Whitt regime,
--   $$\frac{N-\lambda(N)}{\sqrt N}\to\beta ,$$
--   and let $n(N)\in\mathbb N$ satisfy $n(N)/\sqrt N\to0$. Put $\bar N=N-n(N)$ (truncated subtraction) and $\bar\lambda(\bar N)=\lambda(N)$. Then the reduced system is again in the Halfin–Whitt regime with the same parameter:
--   $$\frac{\bar N-\bar\lambda(\bar N)}{\sqrt{\bar N}}=\frac{N-n(N)-\lambda(N)}{\sqrt{N-n(N)}}\;\longrightarrow\;\beta\qquad(N\to\infty).$$
--
--   In the proof of Proposition 5.1, Claim (i), the paper uses this to view the MJSQ$(n(N))$ scheme with $N$ servers as the ordinary JSQ policy with $\bar N$ servers and arrival rate $\lambda(N)$. That system has the same diffusion parameter $\beta$, hence the same diffusion limit (2.4).
--
--   **Formalization Note** $\bar N$ is the natural-number difference `N - n N`. Since $n(N)\le N$ for all large $N$, this agrees with the real difference eventually. The source's display reads $(\bar N-\bar\lambda(\sqrt{\bar N}))/\bar N$, a typographical slip for the expression above, which is the one it then evaluates.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i), display after 'define N̄ = N − n(N)'

import Mathlib

open Filter Topology

namespace PowerOfDUniversality.Diffusion

/-- **The Halfin–Whitt condition for the reduced system** (proof of Proposition 5.1, Claim (i),
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32). If
`(N − λ(N))/√N → β` and `n(N)/√N → 0`, then with `N̄ = N − n(N)` servers and the same arrival rate,
`(N̄ − λ(N))/√N̄ → β`: the MJSQ(`n(N)`) scheme, viewed as ordinary JSQ on `N̄` servers, is again in
the Halfin–Whitt regime with the same `β`. -/
theorem proposition_5_1_hw_shift (β : ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (hHW : Tendsto (fun N : ℕ => ((N : ℝ) - lam N) / Real.sqrt N) atTop (𝓝 β))
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((N - n N : ℕ) : ℝ) - lam N) / Real.sqrt ((N - n N : ℕ) : ℝ))
      atTop (𝓝 β) := by
  sorry

end PowerOfDUniversality.Diffusion

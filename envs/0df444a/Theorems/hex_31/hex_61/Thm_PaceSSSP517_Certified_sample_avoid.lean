-- Prove2me | Theorems.hex_31.hex_61.Thm_PaceSSSP517_Certified_sample_avoid
-- name    : PaceSSSP517.Certified.sample_avoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:08.982185+00:00
-- url     : https://prove2.me/theorems/31619519-d90c-45ea-a30e-dc1939848fb1
-- title:
--   Missing a fixed edge set under independent sampling
-- statement:
--   Probability that independent sampling misses a fixed edge set.
--
--   Let $l$ be a duplicate-free list of edges, sample $F$ by including each listed edge independently with probability $p_e$, and let $B$ be a set of listed edges. If $x_e$ are real numbers with $\min\{1,x_e\}\le p_e$ for every $e\in B$, then
--   $$\Pr[F\cap B=\emptyset]\le\exp\Big(-\sum_{e\in B}x_e\Big).$$
--
--   With $x_e=s_rq_e/Q^{(r)}$ this is the estimate $\prod_{e\in B}(1-p_e)\le\exp(-\tfrac{s_r}{Q^{(r)}}\sum_{e\in B}q_e)$ in the proof of the sampling lemma (it also covers the case where some $p_e=1$, in which the probability is $0$).
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 17, Appendix A.3 (displayed product bound)

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem sample_avoid {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n))
    (hl : l.Nodup) (B : Finset (Edge n)) (hB : B ⊆ l.toFinset) (x : Edge n → ℝ)
    (hx : ∀ e ∈ B, min 1 (x e) ≤ (p e : ℝ)) :
    probability (sampleEdges p hp l) {F | ∀ e ∈ B, e ∉ F} ≤
      ENNReal.ofReal (Real.exp (-∑ e ∈ B, x e)) := by sorry

end PaceSSSP517.Certified

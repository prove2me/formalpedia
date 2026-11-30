-- Prove2me | Theorems.hex_39.hex_2c.Thm_PaceSSSP517_Certified_sample_support
-- name    : PaceSSSP517.Certified.sample_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:18.850788+00:00
-- url     : https://prove2.me/theorems/392cd05b-a931-598c-bb68-19eddb01659b
-- title:
--   Support of independent Bernoulli edge sampling
-- statement:
--   Support of the independent edge-sampling kernel.
--
--   Let $l$ be a list of edges and let $p_e\in[0,1]$ be inclusion probabilities. Sample a set $F$ by including each listed edge independently with probability $p_e$. Every set $F$ of positive probability satisfies
--
--   1. $F\subseteq l$;
--   2. every listed edge with $p_e=1$ belongs to $F$;
--   3. no listed edge with $p_e=0$ belongs to $F$.
--
--   This is the elementary support description of the sampling step of Algorithm 1, line 3; it shows that realized samples are legal sample traces.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 6, Algorithm 1 line 3

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem sample_support {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n)) :
    ∀ F ∈ (sampleEdges p hp l).support, F ⊆ l.toFinset ∧
      (∀ e ∈ l, p e = 1 → e ∈ F) ∧ (∀ e ∈ l, p e = 0 → e ∉ F) := by sorry

end PaceSSSP517.Certified

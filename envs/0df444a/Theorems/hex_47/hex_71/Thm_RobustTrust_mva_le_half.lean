-- Prove2me | Theorems.hex_47.hex_71.Thm_RobustTrust_mva_le_half
-- name    : RobustTrust.mva_le_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:18.519218+00:00
-- url     : https://prove2.me/theorems/47718fd8-fc2a-5397-8f8a-af950124b86f
-- title:
--   $\mathrm{MVA}(\tau)\le 1/2$
-- statement:
--   Let $\mu_0$ be a full-support prior on the finite state space $\Omega$, and let $\tau$ be a Bayes-plausible distribution of posteriors with barycenter $\mu_0$ whose support spans a subspace of $\mathbb R^\Omega$ of dimension $R(\tau)\ge 2$. Then
--   $$\mathrm{MVA}(\tau)\le \tfrac12.$$
--
--   The reason is that when the adviser's information is nondegenerate, a misaligned adviser who is in the minority cannot fully undo the information carried by truthful reports. Applying a common reporting kernel to two conditional distributions cannot increase their total-variation distance.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (3), p. 23 (PDF 24); Lemma 6 part 1, p. 55 (PDF 56), and 'Infinite M' upper bound, p. 59 (PDF 60)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_le_half {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) : mva τ μ₀ ≤ 1 / 2 := by sorry

end RobustTrust

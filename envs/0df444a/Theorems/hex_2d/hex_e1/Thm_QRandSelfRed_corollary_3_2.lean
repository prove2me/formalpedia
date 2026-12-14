-- Prove2me | Theorems.hex_2d.hex_e1.Thm_QRandSelfRed_corollary_3_2
-- name    : QRandSelfRed.corollary_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:17.712285+00:00
-- url     : https://prove2.me/theorems/2de13e67-00dc-5dc5-ae2e-143266033211
-- title:
--   Corollary 3.2 — Pr[BR(v) = Mv] ≥ ε^{2t+1} for v in a subspace with the BR sampling property
-- statement:
--   Let $\mathcal O:\mathbb F^n\to\mathbb F^n$, $M\in\mathbb F^{n\times n}$, $0<\varepsilon\le1$, $t\ge1$, and let $V$ be a subspace with the sampling property of Lemma 3.1: for every $v\in V$, if $a_1,\dots,a_t,b_1,\dots,b_{t-1}$ are uniform and independent and $b_t=\sum_ia_i-\sum_{i<t}b_i-v$, then $\Pr[a_1,\dots,a_t,b_1,\dots,b_t\in A]\ge\varepsilon^{2t+1}$, $A=\{z:\mathcal O(z)=Mz\}$. Then every $v\in V$ satisfies $\Pr[\mathrm{BR}(v)=Mv]\ge\varepsilon^{2t+1}$, where $\mathrm{BR}(v)=\sum_{i\le t}\mathcal O(a_i)-\sum_{i\le t}\mathcal O(b_i)$.
--
--   Differences from the source:
--   - generalization: the subspace V of Lemma 3.1 (A of density ≥ ε, 0 < ε ≤ 1/2, t ≥ log(1/ε)/2 + 1) → every subspace V with Lemma 3.1's sampling property (BRSampling), every t ≥ 1, every 0 < ε ≤ 1; reason: the proof uses only the sampling property, which Lemma 3.1 asserts of its V; the printed corollary is the special case
--   - encoding: probability over uniform independent a_1..a_t, b_1..b_{t−1} → unifProb over (Fin t → 𝔽^n) × (Fin (t−1) → 𝔽^n); reason: the same distribution
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Corollary 3.2, p. 13

import Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR

namespace QRandSelfRed

open Matrix

/-- **Corollary 3.2** (arXiv:2609.39823v1, Corollary 3.2, p. 13). "For the subspace `V` of
Lemma 3.1, every `v ∈ V` satisfies `Pr[BR(v) = Mv] ≥ ε^{2t+1}`."

Stated for every subspace `V` with the sampling property that Lemma 3.1 asserts of its subspace
(`BRSampling`: for every `v ∈ V` a uniform BR trial `(a_1..a_t, b_1..b_{t−1})` with derived
`b_t` has all `2t` points in the good set `{z : 𝒪(z) = Mz}` with probability `≥ ε^{2t+1}`).
The probability is over the uniform trial `(a, b)`; `BR(v) = Σ_i 𝒪(a_i) − Σ_i 𝒪(b_i)`. -/
theorem corollary_3_2 {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ) (ht : 1 ≤ t) (V : Submodule 𝔽 (Fin n → 𝔽))
    (hV : BRSampling M O ε t V) :
    ∀ v ∈ V,
      unifProb (fun ab : (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽) =>
        brSample O ab.1 ab.2 v = M *ᵥ v) ≥ ε ^ (2 * t + 1) := by sorry

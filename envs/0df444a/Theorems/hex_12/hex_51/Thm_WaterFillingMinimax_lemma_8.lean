-- Prove2me | Theorems.hex_12.hex_51.Thm_WaterFillingMinimax_lemma_8
-- name    : WaterFillingMinimax.lemma_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:09.298985+00:00
-- url     : https://prove2.me/theorems/1251a2cc-e31c-54cd-b67b-b0b81adc1c8e
-- title:
--   Lemma 8 — fractional matching $\mathrm{FM}_c$: water-filling is minimax optimal and $\mathrm{CR}=\min_{k\in[n]}M_k$
-- statement:
--   Let $n\ge1$ and $c>0$. Then:
--   1. water-filling achieves the minimax optimal competitive ratio for maximizing $\mathrm{FM}_c(x)=\sum_{i\in[n]}\min(c,x(i))$: $\mathrm{CR}^{\max}_{n,\mathrm{FM}_c}(\mathcal A)\le\mathrm{CR}^{\max}_{n,\mathrm{FM}_c}(\mathrm{WF})$ for every randomized policy $\mathcal A$;
--   2. $\mathrm{CR}^{\max}_{n,\mathrm{FM}_c}(\mathrm{WF})=\min_{k\in[n]}M_k$, where $M_k=\frac1k\sum_{i=0}^{k}\min(1,H_k-H_i)$ (Definition 8).
--
--   Differences from the source:
--   - reading: water-filling achieves the minimax optimal competitive ratio → CR(A) ≤ CR(WF) (max) / CR(WF) ≤ CR(A) (min) for every randomized policy A against the oblivious adversary; reason: the paper derives the clause from Corollary 2 (oblivious, randomized policies), p. 35-39
--   - encoding: CR^max_{n,f}(A) = largest α with Reg^max_{(n,:,:),α,f}(A) ≤ 0 (CR^min: smallest α with Reg^min ≤ 0) → crMax = sSup, crMin = sInf in EReal of {α > 0 | Reg ≤ 0}; reason: the paper's largest/smallest α as sup/inf (it need not be attained); EReal so an empty set is ⊥ (max) or ⊤ (min) instead of a real junk 0
--   - encoding: n ∈ ℕ → 1 ≤ n; reason: the paper's ℕ starts at 1 (for n = 0 there is no request sequence and no ratio)
--   - encoding: randomized policies on any probability space → seed space Ω : Type u for a universe u; reason: Lean universe bookkeeping; same policies
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: min_{k ∈ [n]} M_k → ⨅ k : Fin n, fmSeq (k + 1); reason: 0-based index shift; a minimum over a finite non-empty set
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 8, p. 38

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

universe u

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 8** (Fractional Matching Competitive Ratio; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 8, p. 38). For any
number of offline nodes `n` and capacity `c > 0`, water-filling achieves the minimax optimal
competitive ratio for fractional matching `FM_c(x) = Σ_{i ∈ [n]} min(c, x(i))` maximization, and
`CR^max_{n,FM_c}(WF) = min_{k ∈ [n]} M_k` with `M_k = (1/k) Σ_{i=0}^{k} min(1, H_k - H_i)`
(Definition 8).

Formalization Note: `n ≥ 1`; `min_{k ∈ [n]}` is the infimum over `k = 1, …, n` (`k : Fin n`
shifted by one). "Minimax optimal" is `CR^max(A) ≤ CR^max(WF)` for every randomized policy
against the oblivious adversary; `CR^max` is in `EReal`. -/
theorem lemma_8 (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → PolicyFn n), IsRandPolicy μ A →
        crMax n (fracMatch n c) μ A ≤ detCrMax n (fracMatch n c) wfPolicy) ∧
    detCrMax n (fracMatch n c) wfPolicy = ((⨅ k : Fin n, fmSeq (k.val + 1) : ℝ) : EReal) := by sorry

end WaterFillingMinimax

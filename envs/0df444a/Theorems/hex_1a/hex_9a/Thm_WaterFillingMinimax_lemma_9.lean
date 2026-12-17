-- Prove2me | Theorems.hex_1a.hex_9a.Thm_WaterFillingMinimax_lemma_9
-- name    : WaterFillingMinimax.lemma_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:29.235166+00:00
-- url     : https://prove2.me/theorems/1a9a8781-9681-53f8-8a30-30ace5dc1ccf
-- title:
--   Lemma 9 — separable concave objectives: water-filling is minimax optimal and $\mathrm{CR}_{n,f}(\mathrm{WF})\ge\mathrm{CR}_{n,\mathrm{FM}}(\mathrm{WF})$
-- statement:
--   Let $n\ge1$ and let $f(x)=\sum_i\varphi(x(i))$, where $\varphi:\mathbb R_{\ge0}\to\mathbb R_{\ge0}$ is concave and non-decreasing. Then:
--   1. water-filling achieves the minimax optimal competitive ratio for maximizing $f$: $\mathrm{CR}^{\max}_{n,f}(\mathcal A)\le\mathrm{CR}^{\max}_{n,f}(\mathrm{WF})$ for every randomized policy $\mathcal A$;
--   2. $\mathrm{CR}^{\max}_{n,f}(\mathrm{WF})\ge\mathrm{CR}^{\max}_{n,\mathrm{FM}_c}(\mathrm{WF})$ for every capacity $c>0$.
--
--   Differences from the source:
--   - reading: water-filling achieves the minimax optimal competitive ratio → CR(A) ≤ CR(WF) (max) / CR(WF) ≤ CR(A) (min) for every randomized policy A against the oblivious adversary; reason: the paper derives the clause from Corollary 2 (oblivious, randomized policies), p. 35-39
--   - encoding: CR^max_{n,f}(A) = largest α with Reg^max_{(n,:,:),α,f}(A) ≤ 0 (CR^min: smallest α with Reg^min ≤ 0) → crMax = sSup, crMin = sInf in EReal of {α > 0 | Reg ≤ 0}; reason: the paper's largest/smallest α as sup/inf (it need not be attained); EReal so an empty set is ⊥ (max) or ⊤ (min) instead of a real junk 0
--   - encoding: n ∈ ℕ → 1 ≤ n; reason: the paper's ℕ starts at 1 (for n = 0 there is no request sequence and no ratio)
--   - encoding: randomized policies on any probability space → seed space Ω : Type u for a universe u; reason: Lean universe bookkeeping; same policies
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - reading: CR^max_{n,FM}(WF) (capacity unspecified) → CR^max_{n,FM_c}(WF) for every c > 0; reason: FM_c for any c (Lemma 8 shows the ratio does not depend on c; the proof of Lemma 9 uses FM_{c_j} for several capacities)
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 9, p. 39

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

universe u

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 9** (Separable Concave Competitive Ratios; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 9, p. 39). Fix a
separable concave function `f(x) = Σ_i φ(x(i))` with `φ : ℝ_{≥0} → ℝ_{≥0}` concave and
non-decreasing. Water-filling yields the minimax optimal competitive ratio when maximizing `f`,
and `CR^max_{n,f}(WF) ≥ CR^max_{n,FM}(WF)`.

Formalization Note: `n ≥ 1`. `FM` is fractional matching `FM_c` with any capacity `c > 0`
(Lemma 8's value does not depend on `c`); the inequality is stated for every `c > 0`. `φ(0)` may be
positive. "Minimax optimal" is `CR^max(A) ≤ CR^max(WF)` for every randomized policy against the
oblivious adversary; `CR^max` is in `EReal`. -/
theorem lemma_9 (n : ℕ) (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : IsSepConcaveProfile φ) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → PolicyFn n), IsRandPolicy μ A →
        crMax n (sepObj n φ) μ A ≤ detCrMax n (sepObj n φ) wfPolicy) ∧
    ∀ c : ℝ, 0 < c → detCrMax n (fracMatch n c) wfPolicy ≤ detCrMax n (sepObj n φ) wfPolicy := by sorry

end WaterFillingMinimax

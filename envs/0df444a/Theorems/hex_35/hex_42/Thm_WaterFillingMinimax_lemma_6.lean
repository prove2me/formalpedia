-- Prove2me | Theorems.hex_35.hex_42.Thm_WaterFillingMinimax_lemma_6
-- name    : WaterFillingMinimax.lemma_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:32.667798+00:00
-- url     : https://prove2.me/theorems/35429cf1-aafd-599d-b1c6-c9cea16a5aec
-- title:
--   Lemma 6 — Maximin $\min_i\ell(i)$: water-filling is minimax optimal and $\mathrm{CR}=1/n$
-- statement:
--   Let $n\ge1$. Then:
--   1. water-filling achieves the minimax optimal competitive ratio for maximizing $\mathrm{Maximin}(\ell)=\min_{i\in[n]}\ell(i)$: $\mathrm{CR}^{\max}_{n,\mathrm{Maximin}}(\mathcal A)\le\mathrm{CR}^{\max}_{n,\mathrm{Maximin}}(\mathrm{WF})$ for every randomized policy $\mathcal A$;
--   2. $\mathrm{CR}^{\max}_{n,\mathrm{Maximin}}(\mathrm{WF})=1/n$.
--
--   Differences from the source:
--   - reading: water-filling achieves the minimax optimal competitive ratio → CR(A) ≤ CR(WF) (max) / CR(WF) ≤ CR(A) (min) for every randomized policy A against the oblivious adversary; reason: the paper derives the clause from Corollary 2 (oblivious, randomized policies), p. 35-39
--   - encoding: CR^max_{n,f}(A) = largest α with Reg^max_{(n,:,:),α,f}(A) ≤ 0 (CR^min: smallest α with Reg^min ≤ 0) → crMax = sSup, crMin = sInf in EReal of {α > 0 | Reg ≤ 0}; reason: the paper's largest/smallest α as sup/inf (it need not be attained); EReal so an empty set is ⊥ (max) or ⊤ (min) instead of a real junk 0
--   - encoding: n ∈ ℕ → 1 ≤ n; reason: the paper's ℕ starts at 1 (for n = 0 there is no request sequence and no ratio)
--   - encoding: randomized policies on any probability space → seed space Ω : Type u for a universe u; reason: Lean universe bookkeeping; same policies
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 6, p. 37

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

universe u

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 6** (Maximin Competitive Ratio; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 6, p. 37). For any
number of offline nodes `n`, water-filling achieves the minimax optimal competitive ratio for
maximizing `Maximin(ℓ) = min_{i ∈ [n]} ℓ(i)`, and `CR^max_{n,Maximin}(WF) = 1/n`.

Formalization Note: `n ≥ 1`. "Minimax optimal" is `CR^max(A) ≤ CR^max(WF)` for every randomized
policy against the oblivious adversary; `CR^max` is in `EReal`. -/
theorem lemma_6 (n : ℕ) (hn : 1 ≤ n) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → PolicyFn n), IsRandPolicy μ A →
        crMax n (maximinObj n) μ A ≤ detCrMax n (maximinObj n) wfPolicy) ∧
    detCrMax n (maximinObj n) wfPolicy = ((1 / (n : ℝ) : ℝ) : EReal) := by sorry

end WaterFillingMinimax

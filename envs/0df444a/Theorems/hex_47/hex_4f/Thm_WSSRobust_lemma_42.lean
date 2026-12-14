-- Prove2me | Theorems.hex_47.hex_4f.Thm_WSSRobust_lemma_42
-- name    : WSSRobust.lemma_42
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:51:23.693851+00:00
-- url     : https://prove2.me/theorems/474f8712-f640-5cd3-98cb-4030ece1a153
-- title:
--   Lemma 42 (median-of-estimates selection): a selected estimate is within $3r$
-- statement:
--   Let $\hat p^{(1)},\dots,\hat p^{(k)}\in\mathbb R^d$ be estimates with $k$ odd, $p\in\mathbb R^d$ and $r\in\mathbb R$. Suppose at least $\lceil k/2\rceil$ of the estimates satisfy $\tfrac12\|\hat p^{(l)}-p\|_1\le r$. Then:
--
--   - some $l$ has at least $\lceil k/2\rceil$ estimates, itself included, within $\tfrac12\|\cdot\|_1$-distance $2r$ of $\hat p^{(l)}$;
--   - every such $l$ satisfies $\tfrac12\|\hat p^{(l)}-p\|_1\le3r$.
--
--   Differences from the source:
--   - encoding: ⌈k/2⌉ → (k + 1)/2 in ℕ; reason: equal for every natural k
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 42, p. 24

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 42 (Median-of-estimates selection), arXiv:2610.03582v3, p. 24. Let
`p̂^{(1)}, …, p̂^{(k)} ∈ ℝ^d` be estimates, `k` odd, and suppose at least `⌈k/2⌉` of them satisfy
`½‖p̂^{(l)} − p‖₁ ≤ r`. Then some `l` has at least `⌈k/2⌉` estimates (itself included) within
`½‖·‖₁`-distance `2r` of `p̂^{(l)}`, and every such `l` satisfies `½‖p̂^{(l)} − p‖₁ ≤ 3r`.
(`⌈k/2⌉ = (k + 1)/2` in `ℕ`.) -/
theorem lemma_42 {d k : ℕ} (hk : Odd k) (p : Fin d → ℝ) (phat : Fin k → Fin d → ℝ) (r : ℝ)
    (hgood : (k + 1) / 2 ≤ (Finset.univ.filter fun l => tvDist (phat l) p ≤ r).card) :
    (∃ l : Fin k,
      (k + 1) / 2 ≤ (Finset.univ.filter fun m => tvDist (phat m) (phat l) ≤ 2 * r).card) ∧
    ∀ l : Fin k,
      (k + 1) / 2 ≤ (Finset.univ.filter fun m => tvDist (phat m) (phat l) ≤ 2 * r).card →
        tvDist (phat l) p ≤ 3 * r := by sorry

end WSSRobust

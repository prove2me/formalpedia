-- Prove2me | Theorems.hex_40.hex_2d.Thm_KIIDEdgeMatch_lemma_3_10
-- name    : KIIDEdgeMatch.lemma_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:30.651702+00:00
-- url     : https://prove2.me/theorems/402d6e2b-bfaf-5123-8b87-3fc77ae027bd
-- title:
--   Lemma 3.10 — if w(k) ≤ ϵ′n then Δ(k) ≥ c(ρ, ϵ, ϵ′)·n
-- statement:
--   **Lemma 3.10.** Standing assumptions of §3.3: $\epsilon>0$, $\mathrm{LP}^*\ge(1-\epsilon)\,n$, $\rho\in[0,1]$, and $M^*$ a maximum matching. For every realization of the unconstrained Greedy, if $w(k)\le\epsilon' n$ then $\Delta(k)\ge c(\rho,\epsilon,\epsilon')\,n$, where
--   $$c(\rho,\epsilon,\epsilon') = e^\rho+1+\ln\frac{2e^\rho-1}{e-1} - \frac{e(2e^\rho-1)}{e-1}\,\epsilon - \Big(3e^\rho-2+\frac{2e^\rho-1}{e-1}\Big)\cdot2\epsilon'.$$
--
--   Differences from the source:
--   - encoding: w(k), Δ(k) at the end of round k → w and Δ of unconstrained Greedy on every finite arrival list K; reason: per-realization statement
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.10, p. 16 (PDF 17); proof p. 18 (PDF 19)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.10** (arXiv:2606.16537v1, p. 16, PDF 17), Section 3.3 (`LP* ≥ (1 − ϵ)·n`, `ϵ > 0`,
`ρ ∈ [0, 1]`, any maximum matching `M*`): for every realization of the first `k` arrivals of
unconstrained Greedy, if `w(k) ≤ ϵ′·n` then `Δ(k) ≥ c(ρ, ϵ, ϵ′)·n`. -/
theorem lemma_3_10 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (ϵ : ℝ)
    (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ϵ' : ℝ) (M : Finset E) (hM : G.IsMaxMatching M) (K : List E)
    (hw : G.w M ρ K ≤ ϵ' * G.nu) :
    cConst ρ ϵ ϵ' * G.nu ≤ G.Delta M ρ K := by sorry

end KIIDEdgeMatch

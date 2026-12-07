-- Prove2me | Theorems.hex_14.hex_a0.Thm_GeneralQPA_corollary_S4_7
-- name    : GeneralQPA.corollary_S4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:02.056487+00:00
-- url     : https://prove2.me/theorems/14a002ae-e9f4-5200-a285-aad60828f562
-- title:
--   Corollary S4.7 (corrected: α_n not exponentially smaller than the Theorem S4.6 error) — Weyl average of a main term plus a controlled remainder
-- statement:
--   In the setting of Theorem S4.6, let $f_n=g_n+R_n$ with $s>1$, $sr<1$, $|g_n(t)|=O^{(n)}_{d,r,\epsilon}(s^{\|t\|_1})$ and $|R_n(t)|=O^{(n)}_{d,r,\epsilon}(\alpha_n s^{\|t\|_1})$, uniformly in $t$ and $[\bar\varsigma]\in R_\epsilon$. There is $\kappa>0$ depending only on $q,\epsilon,s$ such that, for every $\alpha_n\to0$ with $\alpha_n\ge c_0e^{-\kappa n}$ for some $c_0>0$ and all large $n$,
--
--   $$\langle f_n(t)\rangle_{W(q,[\varsigma])}=\langle g_n(t)\rangle_{G(r)}+O^{(n)}_{d,r,\epsilon}(\alpha_n),$$
--
--   uniformly over $[\bar\varsigma]\in R_\epsilon$. In the applications $\alpha_n=n^{-1}$ or $n^{-2}$.
--
--   **Formalization Note** The paper assumes only $\alpha_n=\Omega^{(n)}(\exp(-n))$, i.e. $\alpha_n\ge Ce^{-n}$ (Section S1 A). That is false: for $d=2$, $q=(0.6,0.4)$, $g_n(t)=s^t$ with $s=1.2$, $R_n=0$, $\epsilon=0.1$, $\alpha_n=e^{-n}$, the difference of the two averages is of order $(sr)^{\epsilon n}=0.8^{0.1n}\gg e^{-n}$ on sectors with $\Delta_{1,2}\approx\epsilon n$. The proof needs $\alpha_n$ to dominate the exponential error of Theorem S4.6, whose rate depends on $d,r,\epsilon,s$; this is what the statement assumes.
--
--   Differences from the source:
--   - correction: α_n = Ω^{(n)}(exp(−n)) → there is κ > 0 (depending only on q, ϵ, s) such that the claim holds for every α_n → 0 with α_n ≥ c₀ e^{−κn} eventually; reason: counterexample to the printed hypothesis (d = 2, q = (0.6, 0.4), g_n(t) = 1.2^t, R_n = 0, ϵ = 0.1, α_n = e^{−n}: the error is of order 0.8^{0.1n}); the proof absorbs the O(e^{−κn}) error of Theorem S4.6 into O(α_n), which needs exactly α_n ≳ e^{−κn}; the applications use α_n = n^{−1}, n^{−2}
--   - reading: estimates uniform in t and [ς̄] ∈ R_ϵ → g_n, R_n may depend on the sector, with bounds uniform over [ς̄] ∈ R_ϵ; reason: as stated
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S4.7, p. 21 (PDF 37)

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S4.7 (Weyl average with a controlled remainder), PDF 37–38. With `q, r, R_ϵ` as in
Theorem S4.6, `f_n = g_n + R_n`, `s > 1`, `s r < 1`, `|g_n(t)| = O(s^{‖t‖₁})` and
`|R_n(t)| = O(α_n s^{‖t‖₁})` uniformly in `t` and `[ς̄] ∈ R_ϵ`, where `α_n → 0`; then
`⟨f_n(t)⟩_{W(q,[ς])} = ⟨g_n(t)⟩_{G(r)} + O^{(n)}_{d,r,ϵ}(α_n)` (Eq. (S116)).
**Corrected:** the printed lower bound `α_n = Ω(exp(−n))` is too weak (the exponential error of
Theorem S4.6 decays at a rate `κ` depending on `d, r, ϵ, s`, which can be far below `1`); the
statement holds when `α_n` is not exponentially smaller than that rate: there is `κ > 0`
(depending only on `q, ϵ, s`) such that the conclusion holds for every `α_n → 0` with
`α_n ≥ c₀ e^{−κ n}` eventually. -/
theorem corollary_S4_7 {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqinj : Function.Injective q) (ϵ s : ℝ) (hϵ : 0 < ϵ) (hs : 1 < s) (hsr : s * rMax q < 1) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (g Rm : ℕ → YD d → (Edge d → ℕ) → ℝ) (α : ℕ → ℝ), Tendsto α atTop (𝓝 0) →
      (∃ c₀ > (0 : ℝ), ∃ N' : ℕ, ∀ n ≥ N', c₀ * Real.exp (-κ * n) ≤ α n) →
      ∀ (C : ℝ) (N₀ : ℕ),
      (∀ n ≥ N₀, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion q ϵ →
        ∀ t, |g n ς t| ≤ C * s ^ tNorm t) →
      (∀ n ≥ N₀, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion q ϵ →
        ∀ t, |Rm n ς t| ≤ C * α n * s ^ tNorm t) →
      ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion q ϵ →
        |weylAvgT q ς (fun t => g n ς t + Rm n ς t) - geomAvg q (g n ς)| ≤ K * α n := by sorry

end GeneralQPA

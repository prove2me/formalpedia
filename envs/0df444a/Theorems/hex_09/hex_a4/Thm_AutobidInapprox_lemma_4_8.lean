-- Prove2me | Theorems.hex_09.hex_a4.Thm_AutobidInapprox_lemma_4_8
-- name    : AutobidInapprox.lemma_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:17.928932+00:00
-- url     : https://prove2.me/theorems/09a44dfb-fe51-5d8f-98c9-6a3b6495b41e
-- title:
--   Lemma 4.8 — safe responsive update rules produce responsive learning sequences (corrected: m⁽¹⁾ ≥ m_safe, μ > 0)
-- statement:
--   For every instance (nonnegative values, $M\ge1$) there is a constant $C$ such that the following holds for every $\mu>0$, $c>0$ and horizon $T\ge1$. Suppose every autobidder $i$ updates $m^{(t+1)}_i=\psi_i(r^{(t)}_i)$ for $1\le t<T$, where $\psi_i:[0,\infty]\to[1,M]$ is nondecreasing, $\psi_i(s')=m_{\mathrm{safe},i}$ for $s'<1$ and $\psi_i(1+s)\ge\min\{M,(1+cs)m_{\mathrm{safe},i}\}$ for $s>0$; that the first multipliers satisfy $m^{(1)}_i\ge m_{\mathrm{safe},i}$; and that the allocations satisfy Items 1-3 of Definition 4.1. Then the sequence is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7) with $\alpha=0$ and $\beta=C/T$.
--
--   Differences from the source:
--   - reading: ψ: (0, ∞) → [1, M] with ψ_i in the first bullet and m_safe in the second → one function ψ_i per autobidder, m_{safe,i} in both bullets; reason: the bullets are stated 'for all i ∈ [n]' and the proof treats each autobidder separately
--   - reading: r^{(t)}_i ∈ (0, ∞) → r^{(t)}_i ∈ [0, ∞] with v/0 = ∞ for v > 0 and 0/0 = 0; ψ_i is defined on [0, ∞]; reason: the ratio is undefined when an autobidder has paid nothing; these conventions keep the update rule total
--   - correction: the initial multipliers and μ are not restricted → m^{(1)}_i ≥ m_{safe,i} and μ > 0; reason: Item 2 of Definition 4.7 at t = 1 needs m^{(1)}_i ≥ m_{safe,i} (the update rule only defines t ≥ 2; the proof says Item 2 'follows by definition'). With μ = 0 the safe multiplier can be the unattained supremum of the dominated multipliers, at which an autobidder can lose money in every round (e.g. the clause autobidder of Theorem 4.9 at M/(1+ε) ties the incumbent at price 1 for value (1+ε)/M), so β = O(1/T) fails. Excluded cases: starting below the safe multiplier, μ ≤ 0
--   - reading: β = O_T(1/T) → ∃ C depending only on the instance, chosen before μ, c, ψ, T and the sequence, with β = C/T; reason: the proof bounds the slack by one round's payment, at most Σ_j M max_i v_ij
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 4.8, p. 21 (PDF 23); proof pp. 33-34 (PDF 35-36)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

namespace AutobidInapprox

/-- **Lemma 4.8** (arXiv:2602.09110v1, pp. 21, 33-34). Let `μ > 0`. Suppose each autobidder `i` updates
`m^{(t+1)}_i = ψ_i(r^{(t)}_i)` for a nondecreasing `ψ_i` with values in `[1, M]` such that
`ψ_i(s') = m_{safe,i}` for every `s' < 1` and `ψ_i(1 + s) ≥ min{M, (1 + cs) m_{safe,i}}` for every
`s > 0`, with one constant `c > 0`, and starts from `m^{(1)}_i ∈ [m_{safe,i}, M]`, while the
allocations satisfy Items 1-3 of Definition 4.1. Then Definition 4.7 holds with `α = 0`,
`β = O_T(1/T)` and this `μ`: there is a constant `C`, depending only on the instance, with
`β = C/T` for every horizon `T`. -/
theorem lemma_4_8 {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid) :
    ∃ C : ℝ, ∀ μ : ℝ, 0 < μ → ∀ c : ℝ, 0 < c → ∀ ψ : N → ℝ≥0∞ → ℝ,
      (∀ i, IsSafeUpdate I.M (I.msafe μ i) c (ψ i)) →
      ∀ T : ℕ, 1 ≤ T → ∀ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ),
        I.IsAuctionSeq T m x →
        (∀ i, I.msafe μ i ≤ m 1 i) →
        (∀ t, 1 ≤ t → t < T → ∀ i, m (t + 1) i = ψ i (I.ratio m x i t)) →
        I.IsResponsive T 0 (C / T) μ m x := by sorry

end AutobidInapprox

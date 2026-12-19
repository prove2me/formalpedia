-- Prove2me | Theorems.hex_46.hex_a3.Thm_CarbonPricingTraffic_section_7_banking_uniqueness
-- name    : CarbonPricingTraffic.section_7_banking_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:28.91989+00:00
-- url     : https://prove2.me/theorems/46a38d7f-0a34-5e36-b125-bf99c0d4d856
-- title:
--   Banking equilibria are unique for strictly monotone travel times
-- statement:
--   This theorem shows that banking equilibria are essentially unique, in analogy with the uniqueness results for credit-market equilibria (Yang and Wang [62]) and Smith's uniqueness theory for monotone equilibria [54] (Section 1.2). It addresses the dynamic-traffic outlook of Section 7.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ that are monotone on $F_s$,
--   $$\bigl\langle\tau_s(u)-\tau_s(v),\,u-v\bigr\rangle\ \ge\ 0\qquad(u,v\in F_s),$$
--   and constant emission factors $g_s$, with $G_s(y)=\sum_qg_{s,q}y_q$. Let $(x^1,t_1)$ and $(x^2,t_2)$ be two banking equilibria for the same aggregate cap $B$: for $k=1,2$,
--   $$t_k\ge0,\qquad x^k_s\in WE_s(t_k)\ \ (s\in S),\qquad\sum_sG_s(x^k_s)\le B,\qquad t_k\Bigl(B-\sum_sG_s(x^k_s)\Bigr)=0 .$$
--   Then:
--
--   1. In every period $s$,
--   $$\bigl\langle\tau_s(x^1_s)-\tau_s(x^2_s),\,x^1_s-x^2_s\bigr\rangle=0 .$$
--   2. If every $\tau_s$ is strictly monotone, i.e. the inner product above is positive for $u\ne v$, then $x^1=x^2$: the banking equilibrium flows are unique, period by period.
--
--   Possibly different market-clearing prices therefore lead to the same flows, and hence the same emissions in every period, under strict monotonicity. Under plain monotonicity they cannot be distinguished by the monotonicity gap of any period.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (Smith [54]; Yang-Wang [62] uniqueness of market equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Uniqueness of banking equilibria for monotone travel times** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic
traffic; uniqueness of market equilibria in the spirit of Yang and Wang [62] and Smith [54],
Section 1.2, p. 8). Periods `s ∈ S` are static instances `N_s` with travel times `τ_s` monotone on
the feasible flows and constant emission factors `g_s`. Let `(x¹, t₁)` and `(x², t₂)` be two banking
equilibria for the same aggregate cap `B` (`t_k ≥ 0`, `x^k_s ∈ WE_s(t_k)`, `∑_s G_s(x^k_s) ≤ B`,
`t_k (B − ∑_s G_s(x^k_s)) = 0`). Then
1. `⟨τ_s(x¹_s) − τ_s(x²_s), x¹_s − x²_s⟩ = 0` in every period `s`;
2. if every `τ_s` is strictly monotone, the two equilibria coincide: `x¹ = x²`. -/
theorem section_7_banking_uniqueness {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow)
    (hmon : ∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible,
      0 ≤ ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip))
    (g0 : ∀ s, (N s).Path → ℝ) (B t₁ t₂ : ℝ) (x₁ x₂ : ∀ s, (N s).Flow)
    (ht₁ : 0 ≤ t₁) (hx₁ : ∀ s, x₁ s ∈ (N s).WE1 (τ s) (g0 s) t₁)
    (hB₁ : ∑ s, (N s).G1 (g0 s) (x₁ s) ≤ B) (hc₁ : t₁ * (B - ∑ s, (N s).G1 (g0 s) (x₁ s)) = 0)
    (ht₂ : 0 ≤ t₂) (hx₂ : ∀ s, x₂ s ∈ (N s).WE1 (τ s) (g0 s) t₂)
    (hB₂ : ∑ s, (N s).G1 (g0 s) (x₂ s) ≤ B) (hc₂ : t₂ * (B - ∑ s, (N s).G1 (g0 s) (x₂ s)) = 0) :
    (∀ s, ∑ ip, (τ s (x₁ s) ip - τ s (x₂ s) ip) * (x₁ s ip - x₂ s ip) = 0) ∧
    ((∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible, u ≠ v →
        0 < ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip)) → x₁ = x₂) := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_33.hex_4b.Thm_RiskBasedADL_characterization_path_independence_leverage_priority
-- name    : RiskBasedADL.characterization_path_independence_leverage_priority
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:27.967879+00:00
-- url     : https://prove2.me/theorems/334b0fdb-44cc-5e91-bdb8-50c9e7cb8391
-- title:
--   Theorem 2.13 — characterization of the minimax leverage policy by path-independence and leverage-priority
-- statement:
--   Fix $n$ and $p_\tau>0$, and let $S=(\mathbb R_+\times\mathbb R_{++})^n$.
--   1. The water-filling (minimax leverage) mechanism $F^{WF}$ satisfies A.9 (reduce-only clearing), A.10 (path-independence) and A.11 (leverage-priority).
--   2. An ADL mechanism $\{F_Q\}_{Q\ge0}$ satisfies A.9–A.11 if and only if $F_Q(s)=F^{WF}_Q(s)$ for every state $s\in S$ and every $Q\in[0,\sum_iq_i]$.
--
--   Here $F^{WF}$ uses the boundary conventions $t_s(0)=\lambda_{\max}(s)$ and $t_s(\sum_iq_i)=0$.
--
--   Differences from the source:
--   - reading: p. 46: A.9–A.11 hold iff the mechanism coincides with the minimax policy for every s and every Q ∈ (0, ∑ qᵢ) → coincidence for every Q in the closed interval [0, ∑ qᵢ]; reason: "if" fails on the open interval: a mechanism equal to F^WF on (0, ∑ qᵢ) but with F₀(s) ≠ s violates A.9; A.9 forces F₀(s) = s and F_{∑qᵢ}(s) = (0, E), the water-filling values, so "only if" is unchanged
--   - reading: A.11 "for sufficiently small Q > 0" → ∃ δ > 0 such that xᵢ(s, Q) = 0 for all i ∉ M(s) and all Q ∈ (0, δ); reason: the standard meaning of "sufficiently small"
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 2.13, p. 14

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism

namespace RiskBasedADL

/-- **Theorem 2.13** (Characterization by path-independence and leverage-priority; arXiv:2603.15963v2, Theorem 2.13,
p. 14; formal version Section A.3.1, p. 46). The minimax leverage (water-filling) mechanism
satisfies Assumptions A.9 (reduce-only clearing), A.10 (path-independence) and A.11
(leverage-priority). Conversely, an ADL mechanism `{F_Q}` on `S = (ℝ₊ × ℝ₊₊)ⁿ` satisfies
A.9–A.11 if and only if it coincides with the water-filling mechanism at every state `s ∈ S` and
every `Q ∈ [0, ∑ᵢ qᵢ]`.

**Formalization Note** The coincidence range is the closed interval `[0, ∑ᵢ qᵢ]`. A.9 forces
`F_0(s) = s` and `F_{∑ qᵢ}(s) = (0, E)`, which are the water-filling values at the endpoints, so
"only if" on `[0, ∑ qᵢ]` is the same as on the open interval `(0, ∑ qᵢ)` of p. 46; "if" needs the
endpoints (a mechanism may be arbitrary at `Q = 0` otherwise). -/
theorem characterization_path_independence_leverage_priority (n : ℕ) (pτ : ℝ) (hpτ : 0 < pτ) :
    (AssumptionA9 (wfMech (n := n) pτ hpτ) ∧ AssumptionA10 (wfMech (n := n) pτ hpτ) ∧
      AssumptionA11 pτ (wfMech (n := n) pτ hpτ)) ∧
    ∀ F : Mechanism n, (AssumptionA9 F ∧ AssumptionA10 F ∧ AssumptionA11 pτ F) ↔
      ∀ (s : State n) (Q : ℝ), 0 ≤ Q → Q ≤ s.totalQ → F Q s = wfMech pτ hpτ Q s := by sorry

end RiskBasedADL

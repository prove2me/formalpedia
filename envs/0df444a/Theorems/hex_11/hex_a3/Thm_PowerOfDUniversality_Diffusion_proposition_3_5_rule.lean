-- Prove2me | Theorems.hex_11.hex_a3.Thm_PowerOfDUniversality_Diffusion_proposition_3_5_rule
-- name    : PowerOfDUniversality.Diffusion.proposition_3_5_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:23:50.23327+00:00
-- url     : https://prove2.me/theorems/11a370ff-2bca-5d01-be65-bcc728e89179
-- title:
--   Proposition 3.5 (S-coupled schemes): $\sum_i|Q^{\Pi_1}_i-Q^{\Pi_2}_i|\le 2\Delta_{\Pi_1,\Pi_2}$
-- statement:
--   Consider two systems with $N$ servers and buffer $b$ that are **S-coupled**: they are driven by the same uniformized clock and the same sequence of marks $M_1,M_2,\dots$, and start from the same occupancy vector $Q(0)$. The first system routes an arrival with mark $m$ to the ordered position $\mathrm{pos}_1(m)$, the second to $\mathrm{pos}_2(m)$; a departure mark at ordered position $k$ acts on the $k$-th ordered server in both systems. Assume that among the first $n$ events every arrival is routed to a position in $\{1,\dots,N\}$ by both rules and every departure is at a position in $\{1,\dots,N\}$.
--
--   Let $Q^{(1)}$ and $Q^{(2)}$ be the occupancy vectors after the first $n$ events, and let $\Delta_n$ be the number of arrivals among these events at which the two systems **differ in decision**, i.e. $\mathrm{pos}_1(M_r)\ne\mathrm{pos}_2(M_r)$. Then
--
--   $$\sum_{i\ge 1}\bigl|Q^{(1)}_i-Q^{(2)}_i\bigr|\;\le\;2\,\Delta_n .$$
--
--   This is Proposition 3.5 of the paper, stated pathwise in the event recursion; evaluated at the number $\Pi(t)$ of clock events in $[0,t]$ it gives $\|Q^{\Pi_1}(t)-Q^{\Pi_2}(t)\|_1\le 2\Delta_{\Pi_1,\Pi_2}(t)$ for all $t\ge0$. It converts a bound on the number of differing decisions (Proposition 3.6) into an $\ell_1$ bound between the two occupancy processes, which is the comparison used for JSQ$(d(N))$ versus JSQ$(n(N),d(N))$ in Claim (iii) of the proof of Proposition 5.1.
--
--   **Formalization Note** The sum runs over all levels; the level-$0$ coordinate equals $N$ in both systems and contributes nothing. The distance is computed in $[0,\infty]$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 14, Proposition 3.5, inequality (3.11)

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Proposition 3.5** (Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2,
p. 14), pathwise form in the uniformized construction. Two S-coupled systems with `N` servers and
buffer `b` run the mark-based dispatch rules `pos₁`, `pos₂` on the same marks `M` from the same
occupancy state `Q₀`. If every arrival among the first `n` events is sent to positions in
`{1, …, N}` by both rules and every departure is at a position in `{1, …, N}`, then after `n`
events `∑_i |Q^{(1)}_i − Q^{(2)}_i| ≤ 2 Δ`, where `Δ` is the number of arrivals among the first
`n` events at which the two systems differ in decision. -/
theorem proposition_3_5_rule (N : ℕ) (b : ℕ∞) (pos₁ pos₂ : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (hQ₀ : IsOccupancy N b Q₀) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ pos₁ (M r) ∧ pos₁ (M r) ≤ N ∧
        1 ≤ pos₂ (M r) ∧ pos₂ (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)) :
    PowerOfDUniversality.Fluid.l1dist (fun i => (stateAfterRule b N pos₁ Q₀ M n i : ℝ))
        (fun i => (stateAfterRule b N pos₂ Q₀ M n i : ℝ)) ≤
      2 * (((Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r))).card : ℝ≥0∞) := by sorry

end PowerOfDUniversality.Diffusion

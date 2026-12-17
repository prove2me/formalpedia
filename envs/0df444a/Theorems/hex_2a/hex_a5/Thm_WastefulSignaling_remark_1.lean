-- Prove2me | Theorems.hex_2a.hex_a5.Thm_WastefulSignaling_remark_1
-- name    : WastefulSignaling.remark_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:23.872737+00:00
-- url     : https://prove2.me/theorems/2aa59f04-18fc-5865-ac75-11b08ae80b28
-- title:
--   Full dissipation iff lower types are eventually shut out
-- statement:
--   Fix agent $i$'s prize value $s>0$ and cost $D\cdot S$ (Assumption 1 part 2 on $[0,1]$). For a sequence of tournaments indexed by $N\ge2$ with $N-1$ opponents $J_N$ (type CDFs $F_{N,j}$ as in Section 5) and $1\le m_N<N$ prizes, let $P^N=P_{J_N,m_N}$ and $A_N$ any separating equilibrium of agent $i$'s game. Then for every $\theta\in(0,1]$: $W_i^{m_N,N}(\theta)\to1$ if and only if $P^N(t)/P^N(\theta)\to0$ for every $t\in[0,\theta)$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: any sequence of tournaments in which opponents' distributions and m_N < N may change with N → opponent sets J N with card N − 1, CDFs F N j and prizes m N with 1 ≤ m N < N, for N ≥ 2; reason: Lean convention for a sequence of tournaments; the identity of the opponents does not enter P
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Remark 1, p. 26 (PDF p. 27)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament

open Set Filter Topology
open scoped ENNReal

namespace WastefulSignaling

/-- **Remark 1** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Remark 1,
p. 26 (PDF p. 27)). Hold agent `i`'s cost function fixed, consider any sequence of tournaments in
which the opponents' type distributions and the number of prizes `m_N < N` may change with `N`,
and write `P_i^N` for agent `i`'s winning probability. Then, for any `θ > 0`, the waste
`W_i^{m_N,N}(θ) → 1` if and only if every type `t < θ` is eventually shut out of contention
relative to type `θ`, i.e. `P_i^N(t)/P_i^N(θ) → 0`.

**Formalization Note.** Agent `i` has fixed prize value `s > 0` and cost `D · S` satisfying
Assumption 1 part 2 on `[0, 1]`. For each `N ≥ 2` the tournament has `N` agents: agent `i` and an
opponent set `J N` of `N − 1` agents, the `j`-th with type CDF `F N j` (density `f N j`, as in
Section 5), and `m N` prizes with `1 ≤ m N < N`; `P_i^N = P_{J N, m N}` with those CDFs. `A N` is
any separating equilibrium of agent `i`'s induced game in tournament `N`. Types `t` range over
`[0, θ)`. -/
theorem remark_1 (D : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (s : ℝ) (hs : 0 < s)
    (hD : ∀ a, 0 ≤ a → 0 ≤ D a) (hS : ∀ θ ∈ Icc (0 : ℝ) 1, S θ ≠ 0)
    (hC : CostAssumption 1 (mulCost D S))
    (J : ℕ → Finset ℕ) (m : ℕ → ℕ) (F f : ℕ → ℕ → ℝ → ℝ)
    (hT : ∀ N, 2 ≤ N → (J N).card = N - 1 ∧ 1 ≤ m N ∧ m N < N ∧
      ∀ j ∈ J N, IsTypeCDF (F N j) (f N j))
    (A : ℕ → ℝ → ℝ)
    (hA : ∀ N, 2 ≤ N →
      IsSeparatingEqPure 1 (fun t => s * winProb (J N) (m N) (F N) t) (mulCost D S) (A N))
    (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun N => waste (fun t => s * winProb (J N) (m N) (F N) t) (mulCost D S) (A N) θ)
        atTop (𝓝 1) ↔
      ∀ t ∈ Ico 0 θ, Tendsto
        (fun N => winProb (J N) (m N) (F N) t / winProb (J N) (m N) (F N) θ) atTop (𝓝 0) := by sorry

end WastefulSignaling

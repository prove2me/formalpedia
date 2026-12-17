-- Prove2me | Theorems.hex_27.hex_26.Thm_WastefulSignaling_proposition_1
-- name    : WastefulSignaling.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:03.423836+00:00
-- url     : https://prove2.me/theorems/27269857-9c65-509a-8f66-f9e551e20b30
-- title:
--   Tournament waste rises with N, falls with m, and tends to 1 for symmetric agents
-- statement:
--   In the signaling tournament with agents $1..N$ (Section 5 assumptions) and $m$ prizes, for any agent $i$ and every $\theta\in(0,1]$: $W_i^{m,N}(\theta)\le W_i^{m,N'}(\theta)$ for $1\le m<N\le N'$; $W_i^{m',N}(\theta)\le W_i^{m,N}(\theta)$ for $1\le m\le m'<N$; and if agents are symmetric, $W_i^{m,N}(\theta)\to1$ as $N\to\infty$ for fixed $m$. Here $W_i^{m,N}$ is the waste ratio of any separating equilibrium of agent $i$'s induced game with benefit $s_iP_{\{1..N\}\setminus\{i\},m}$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - reading: increasing in N and decreasing in m → weakly (≤) at every θ ∈ (0, 1]; reason: the proof goes through Theorem 3, which gives a weak inequality (pp. 24–25); Proposition 6's proof uses W^{m,N} ≥ W^{m,N₀}
--   - reading: agent i's waste ratio W_i^{m,N} in the tournament → waste ratio of the induced single-agent game (s_i·P_{{1..N}∖{i},m}, C_i) on [0,1]; reason: this is the paper's own definition of the tournament's separating equilibrium (pp. 15–16)
--   - reading: continuous density f_i(θ) > 0 for θ > 0 → f_i continuous and positive on (0, 1]; reason: Section 5.1's F = θ^z with z < 1 has a density unbounded at 0
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 1, p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament

open Set Filter Topology
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 1** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 1, p. 16 (PDF p. 17)). In a signaling tournament with `m` prizes and `N` agents,
any agent `i`'s waste ratio `W_i^{m,N}(θ)` is increasing in `N` and decreasing in `m` at every
type `θ > 0`. Furthermore, if agents are symmetric, then for any `θ > 0`,
`lim_{N→∞} W_i^{m,N}(θ) = 1`.

**Formalization Note.** A universe of agents `1, 2, …`, agent `i` described by
`(D i, S i, s i, F i)` with density `f i`, satisfying the Section 5 assumptions
(`IsTournamentAgent`). `W_i^{m,N}` is the waste ratio of a separating equilibrium of agent `i`'s
induced single-agent game on `[0, 1]` with benefit `s_i · P_{{1..N}∖{i}, m}` and cost
`D_i · S_i` (the paper's reduction, pp. 15–16); every separating equilibrium is covered.
"Increasing"/"decreasing" are weak (the proof goes through Theorem 3, which gives `≥`).
Monotonicity in `N` compares `m < N ≤ N'` with `1 ≤ m` and `1 ≤ i ≤ N`; monotonicity in `m`
compares `1 ≤ m ≤ m' < N`. The limit: with symmetric agents, fixed `m ≥ 1`, agent `i ≥ 1`, and
any choice of separating equilibria `A N` for all `N` with `i ≤ N` and `m < N`. -/
theorem proposition_1 (D : ℕ → ℝ → ℝ) (S : ℕ → ℝ → ℝ≥0∞) (s : ℕ → ℝ) (F f : ℕ → ℝ → ℝ)
    (hag : ∀ i, 1 ≤ i → IsTournamentAgent (D i) (S i) (s i) (F i) (f i)) :
    (∀ (m N N' i : ℕ) (A A' : ℝ → ℝ), 1 ≤ m → m < N → N ≤ N' → 1 ≤ i → i ≤ N →
      IsSeparatingEqPure 1 (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) A →
      IsSeparatingEqPure 1 (tournamentBenefit (s i) F N' m i) (mulCost (D i) (S i)) A' →
      ∀ θ ∈ Ioc (0 : ℝ) 1,
        waste (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) A θ ≤
          waste (tournamentBenefit (s i) F N' m i) (mulCost (D i) (S i)) A' θ) ∧
    (∀ (m m' N i : ℕ) (A A' : ℝ → ℝ), 1 ≤ m → m ≤ m' → m' < N → 1 ≤ i → i ≤ N →
      IsSeparatingEqPure 1 (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) A →
      IsSeparatingEqPure 1 (tournamentBenefit (s i) F N m' i) (mulCost (D i) (S i)) A' →
      ∀ θ ∈ Ioc (0 : ℝ) 1,
        waste (tournamentBenefit (s i) F N m' i) (mulCost (D i) (S i)) A' θ ≤
          waste (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) A θ) ∧
    ((∀ j, 1 ≤ j → D j = D 1 ∧ S j = S 1 ∧ s j = s 1 ∧ F j = F 1) →
      ∀ (m i : ℕ) (A : ℕ → ℝ → ℝ), 1 ≤ m → 1 ≤ i →
        (∀ N, i ≤ N → m < N →
          IsSeparatingEqPure 1 (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) (A N)) →
        ∀ θ ∈ Ioc (0 : ℝ) 1,
          Tendsto (fun N => waste (tournamentBenefit (s i) F N m i) (mulCost (D i) (S i)) (A N) θ)
            atTop (𝓝 1)) := by sorry

end WastefulSignaling

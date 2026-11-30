-- Prove2me | Theorems.hex_3e.hex_52.Thm_WeightedSpectralSketch_LowerBound_transition_prob
-- name    : WeightedSpectralSketch.LowerBound.transition_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:26.527216+00:00
-- url     : https://prove2.me/theorems/3e52c651-cbf0-55dd-b183-e8ef7f37dc09
-- title:
--   A fixed ordered pair of blocks is a transition with high probability
-- statement:
--   Let $\ell\ge2$ be even, $t\ge1$, $s\ge0$, $b=t+s+1$, and let $R$ be a vertex set of size $\ell b$ with an incidence sketch matrix $B=[b_e:e\in\binom R2]$ of dimension $N$. Every block of the ring has $t$ reserve slots, $s$ auxiliary slots and one spare slot; under a uniform labeling $\sigma$ the reserve and auxiliary vertex sets of block $i$ are $\mathcal T_i,\mathcal S_i$, and $x,y$ are the vertices in the spare slots of blocks $0$ and $\ell/2$.
--
--   For distinct blocks $i\ne j$, call $i\to j$ a *transition* if $x$ is reserve-good for $\mathcal T_i$ and for $\mathcal T_j$ and
--   $$\mathrm{lev}_{\beta^x}\big((\beta^v)_{v\in\mathcal S_i}\big)\le1,$$
--   where $\beta^v=B_{y,\mathcal T_i}\alpha^{(v)}_{y,\mathcal T_i}-B_{y,\mathcal T_j}\alpha^{(v)}_{y,\mathcal T_j}$ is the difference of root-star terms when $v$ is reserve-good for both reserves and $\beta^v=0$ otherwise (this is the event $E_1$ of the source). Then
--   $$\Pr_\sigma\{i\to j\text{ is a transition}\}\ge1-\frac{8N}{|R|(t+1)}-\frac{4t}{s+1}.$$
--
--   This is the probability estimate used by the routing argument (Lemma 5.5) to show that few arrows are missing.
--
--   **Formalization Note** The transition is the published `IsTransition`; probability is the uniform `prob` over labelings `Fin ℓ × Fin (t + s + 1) ≃ R`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, p. 16, proof of Lemma 5.4 (lower bound on Pr{E_1}); transitions defined on p. 17

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve

open Matrix

namespace WeightedSpectralSketch.LowerBound

/-- Proof of Lemma 5.4, p. 16 (lower bound on `Pr{E₁}`): for distinct block indices `i, j`, under
the uniform ring labeling, `i → j` is a transition (the event `E₁`: `x` is reserve-good for `T_i`
and `T_j` and `lev_{β^x}((β^v)_{v ∈ S_i}) ≤ 1`) with probability at least
`1 - 8N/(|R|(t+1)) - 4t/(s+1)`. -/
theorem transition_prob {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ) (ht : 0 < t)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * (t + s + 1)) {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (hB : IsIncidence B) (i j : Fin ℓ) (hij : i ≠ j) :
    1 - 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) - 4 * (t : ℝ) / (s + 1) ≤
      prob (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R => IsTransition B σ i j) := by sorry

end WeightedSpectralSketch.LowerBound

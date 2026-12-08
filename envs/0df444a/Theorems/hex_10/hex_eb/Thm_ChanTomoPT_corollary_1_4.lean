-- Prove2me | Theorems.hex_10.hex_eb.Thm_ChanTomoPT_corollary_1_4
-- name    : ChanTomoPT.corollary_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:07.20427+00:00
-- url     : https://prove2.me/theorems/10ebc399-bae1-5258-bd05-4e1e62c8a0d8
-- title:
--   Corollary 1.4 (corrected: r ≤ d) — mixed state tomography needs Ω(dr/ε²) samples
-- statement:
--   There are $c,\varepsilon_0,N_0>0$ such that for $1\le r\le d$ with $dr\ge N_0$ and $\varepsilon\in(0,\varepsilon_0]$, every measurement on $n$ copies of an unknown $d$-dimensional state of rank at most $r$ that outputs an estimate within trace norm error $\varepsilon$ with probability at least $2/3$ (for every such state) uses $n\ge c\,dr/\varepsilon^2$ samples.
--
--   Differences from the source:
--   - correction: all r → r ≤ d; reason: the rank never exceeds d, so for r > d the rank-≤ r states are all states, whose tomography needs O(d²/ε²) samples independently of r, while d r/ε² grows without bound
--   - reading: Ω → an absolute constant c and thresholds ε ≤ ε0, d r ≥ N0 chosen before d, r, ε; reason: the proof goes through Theorem 6.2, which needs them; the threshold also excludes d = 1 (a single state)
--   - encoding: positive integer r → hypothesis 1 ≤ r; reason: Lean natural numbers include 0
--   - encoding: a tomography algorithm using n samples → any POVM on ρ^{⊗n} with outcomes labelled by estimates; reason: joint measurements contain adaptive single-copy ones
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Corollary 1.4, p. 6

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Corollary 1.4** (optimal lower bound for state tomography; corrected: `r ≤ d`;
arXiv:2604.17369v2, Corollary 1.4, p. 6). Tomography of a `d`-dimensional mixed state of rank at
most `r` to within trace norm error `ε` requires `Ω(d r / ε²)` samples.

Reading of `Ω`: an absolute constant `c > 0` and thresholds `ε₀, N₀ > 0` chosen before `d, r, ε`;
the bound holds for `ε ≤ ε₀` and `d r ≥ N₀`. A tomography algorithm is any measurement (POVM) on
`n` copies `ρ^{⊗n}` with outcomes labelled by estimates `σ`, succeeding
(`‖σ − ρ‖₁ ≤ ε`) with probability at least `2/3` for every density matrix `ρ` of rank at most `r`.
Correction: `r ≤ d` (the rank of a `d`-dimensional state never exceeds `d`). The case `d = 1`
(a single state) is excluded by the threshold `d r ≥ N₀`. -/
theorem corollary_1_4 :
    ∃ c ε0 N0 : ℝ, 0 < c ∧ 0 < ε0 ∧ 0 < N0 ∧
      ∀ d r : ℕ, 1 ≤ r → r ≤ d → N0 ≤ (d : ℝ) * r →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ (n : ℕ) (ι : Type) (P : StatePOVM d n ι)
          (est : ι → Matrix (Fin d) (Fin d) ℂ),
          (∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef → ρ.trace = 1 → ρ.rank ≤ r →
            (2 / 3 : ℝ) ≤ ∑' i, if WildeQIT.traceNorm (est i - ρ) ≤ ε then P.prob ρ i else 0) →
          c * d * r / ε ^ 2 ≤ n := by sorry

end ChanTomoPT

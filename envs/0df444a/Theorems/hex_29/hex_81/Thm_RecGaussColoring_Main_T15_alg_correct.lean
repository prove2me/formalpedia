-- Prove2me | Theorems.hex_29.hex_81.Thm_RecGaussColoring_Main_T15_alg_correct
-- name    : RecGaussColoring.Main.T15.alg_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:42.448836+00:00
-- url     : https://prove2.me/theorems/2981aa6f-28c4-4267-a2da-66ddc8d832a5
-- title:
--   Correctness of the explicit randomized independent-set algorithm (rational c)
-- statement:
--   Let $c$ be rational with $0 < c < c^\dagger$. There is $n_0$ such that the following holds for every $3$-colorable graph $G$ on $n \ge n_0$ vertices with maximum degree at most $n^{3(1+c)/(5+3c)}$, and every $N$ at least the coin budget $n^2 \cdot n \cdot b$ of the algorithm. Among the coin strings $s \in \{0,1\}^N$, at least a fraction $1 - 1/n$ make the algorithm `alg c` of `RecGaussColoring_T15_Alg` output the characteristic vector of an independent set $S$ with
--   $$|S| \;\ge\; \frac1{16}\, n^{1-1/(5+3c)}.$$
--
--   This is the correctness half of Theorem 1.5 for the explicit algorithm. The other half, `alg_ram`, is its integer-RAM implementation.
--
--   **Formalization Note.** Suggested proof: `sdp_correct` gives the matrix $W$, `threshold_correct` gives the threshold, and `trial_success` bounds each of the $n^2$ trials on disjoint coin blocks. Amplification gives failure probability at most $(1 - n^{-1}/32)^{n^2} \le 1/n$. Every trial output is independent, by maximality of the greedy matching.
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 submission #295), Theorem 1.5 (p. 5) and its proof in §3.2 (p. 21); Gaussian sampler: STOC2027BoolCSP Lemma 7.3.

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15

open Classical in
/-- Correctness of the explicit algorithm `alg c` (rational `c`): on every sparse 3-colorable
graph with `n ≥ n₀`, for every coin length `N` covering its coin budget, at least a
`1 - 1/n` fraction of the coin strings yield (the characteristic vector of) an independent set of
size at least `n^{1-1/(5+3c)}/16`. -/
theorem alg_correct (c : ℚ) (hc : 0 < c) (hcD : (c : ℝ) < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ N : ℕ, coinBudget I.n ≤ N →
      1 - 1 / (I.n : ℚ) ≤
        ((Finset.univ.filter fun s : Fin N → Bool =>
            GoodIndependent (1/16) (independentExponent c) I
              (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℚ) / 2 ^ N := by sorry

end RecGaussColoring.Main.T15

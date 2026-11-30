-- Prove2me | Theorems.hex_2a.hex_33.Thm_DirectedGlobalMincut_Sampling_geometric_guess
-- name    : DirectedGlobalMincut.Sampling.geometric_guess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:11:52.360471+00:00
-- url     : https://prove2.me/theorems/2a338291-a194-4211-915c-664a9b28f7ff
-- title:
--   A power of $5/4$ guesses $\lambda$ within factor $5/4$, giving $L\le\lambda<4L/3$
-- statement:
--   A geometric guess of the rooted min-cut value.
--
--   Let $\lambda\ge1$ be a real number (in the application, the rooted min-cut value of a graph with positive integer weights). Then some power of $5/4$ approximates $\lambda$ from above within a factor $5/4$: there is $j\in\mathbb N$ with
--
--   $$\lambda\le C_j\le\tfrac54\lambda,\qquad C_j=(5/4)^j .$$
--
--   Consequently $L_j=\tfrac45C_j$ satisfies
--
--   $$L_j\le\lambda<\tfrac43L_j .$$
--
--   This is footnote 1 of the paper. Instead of Quanrud's approximation algorithm, one may try the $O(\log(mW))=O(\log n)$ geometric guesses $C_j$, each defining $q=w/L_j$. The guess with $\lambda\le C_j\le 5\lambda/4$ yields exactly the condition $L\le\lambda<4L/3$ used in the proof of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3, footnote 1 ('We can avoid calling Quanrud's algorithm by using standard binary search to find C such that lambda <= C <= 5 lambda/4') together with 'Set L = 4C/5, so L <= lambda < 4L/3'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
namespace DirectedGlobalMincut.Sampling

theorem geometric_guess (lam : ℝ) (hlam : 1 ≤ lam) :
    ∃ j : ℕ, lam ≤ (5 / 4 : ℝ) ^ j ∧ (5 / 4 : ℝ) ^ j ≤ 5 / 4 * lam ∧
      4 / 5 * (5 / 4 : ℝ) ^ j ≤ lam ∧ lam < 4 / 3 * (4 / 5 * (5 / 4 : ℝ) ^ j) := by sorry

end DirectedGlobalMincut.Sampling

-- Prove2me | Theorems.hex_41.hex_ef.Thm_FullFormalization_refineCandidate_apply_of_ge
-- name    : FullFormalization.refineCandidate_apply_of_ge
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T06:04:05.639301+00:00
-- url     : https://prove2.me/theorems/41ef3765-39fc-47fa-a360-9f65c2116a93
-- title:
--   A refinement proposal leaves coordinates $\ge N$ untouched
-- statement:
--   A refinement proposal is the incumbent shifted by a multiple of the unit vector of the current axis,
--   $$\mathrm{refineCandidate}(D,b,s)(j) = b(j) + \mathrm{sign}(D,s)\cdot\mathrm{size}(D,s)\cdot\mathrm{axisVec}\big(D,\mathrm{refineAxis}(D,s)\big)(j),$$
--   where $\mathrm{size}(D,s) = (1/2)^{s/D}$ is the halving amplitude and $\mathrm{sign}(D,s)$ the alternating sign of the strategy. Because $s < N \le D$ forces $\mathrm{refineAxis}(D,s) = s < N$, the axis vector vanishes at every coordinate $j \ge N$, so
--   $$\mathrm{refineCandidate}(D,b,s)(j) = b(j) \qquad (j \ge N).$$
--   The hidden coordinates $N,\dots,2N$ of the incumbent are therefore never perturbed.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §30 (refinement loop, source lines 2579-2585); Lean: FullFormalization.GridRefine lines 313-325

-- Generated from F:/20261008/FullFormalization\FullFormalization\GridRefine.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.GridRefine

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, section 30
  (source lines 2561-2626), strategy 5 of section 21 (source line 2083).

  The source states, in lines 2565-2585:

      opening = min (2D+1, max(1, floor(N/2)))
      the opening probes contain 0, the other probes are fixed-amplitude points
      on the positive and negative coordinate axes; within the N budget the
      coordinate indices involved are < N; the axes of the refinement steps are
      `step mod D`, and since N < D = 2N+1 no high-index coordinate is reached
      inside the budget.

  The complete semantics are those of the frozen implementation that section 19
  authorises and section 35's cross-check script imports
  (`F:\Hardy_Run_2026-10-07_001215\workflow\hgcore\blackbox_algos.py`,
  `probe_list` and `_grid_then_refine`):

      points = [(0,)*dimension]
      for axis in range(dimension):
          for sign in (2, -2):
              point = [0]*dimension; point[axis] = sign; points.append(point)

      opening = min(len(points), max(1, spec.query_budget // 2))
      for index in range(opening):
          point = points[index]; answer = oracle.query(point)
          if best_value is None or answer["value"] < best_value: best = point
      size = 1
      for step in range(spec.query_budget - opening):
          axis = step % dimension
          sign = 1 if (step // dimension) % 2 == 0 else -1
          candidate = list(best); candidate[axis] += sign * size
          answer = oracle.query(candidate)
          if answer["value"] < best_value: best = candidate
          if (step + 1) % dimension == 0: size = size / 2
      oracle.finish(best)

  `probeList`, `probeAt`, `opening`, `refineAxis`, `refineSize`, `refineSign`,
  `refineCandidate`, `openQueries`, `openBest`, `refineLoop` and `run` below are
  that program, statement for statement:

  * `probeList D` is `[0] ++ [+2 e_0, -2 e_0, +2 e_1, -2 e_1, ...]`, so its
    length is `2*D+1` (`probeList_length`), and the index-to-axis/sign rule is
    `probeAxis` / `probeSign` (`probeAt_odd`, `probeAt_even`);
  * `opening N D = min (2*D+1) (max 1 (N/2))` is line 2565 verbatim, with the
    budget written `N` (`opening`, `opening_eq`);
  * the opening best is seeded by the first probe, which is the origin
    (`one_le_opening`: the opening is never empty), exactly as the frozen
    `best_value = None` makes the first query the initial incumbent — and the
    first query is the origin, so the fold from `0` below is that same program;
  * `refineAxis D s = s % D` is line 2579 verbatim;
  * `refineSign D s` uses `(s / D) % 2`, and `refineSize D s = (1/2)^(s / D)`,
    because the number of halvings completed before step `s` is exactly
    `s / D` (source line 2581: `if (step+1) % D == 0: size /= 2`);
  * the query count is exactly the budget (`run_queries_length`).

  All arithmetic below is in `ℕ` and `ℝ`; the source's "grid" is the coordinate
  grid of `EuclideanSpace ℝ (Fin D)`, and section 23's dimension `D = 2N+1`
  enters as `gridDim N`.

  A note on notation: every scalar multiple of a vector is written with an
  explicitly typed scalar (`(2 : ℝ) • v`, not `2 • v`), because a bare numeral
  in a `•` is elaborated at `ℕ` and would silently mean `nsmul`.
-/

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_06.hex_d0.Def_GridRefine
import Definitions.hex_04.hex_e0.Def_PortfolioDefinitions
import Theorems.hex_ab.hex_0c.Thm_FullFormalization_axisVecOf_apply
import Theorems.hex_7e.hex_5b.Thm_FullFormalization_axisVecOf_apply_eq_zero
import Theorems.hex_e7.hex_59.Thm_FullFormalization_axisVecOf_of_lt
import Theorems.hex_4f.hex_23.Thm_FullFormalization_axisVec_apply
import Theorems.hex_66.hex_69.Thm_FullFormalization_lt_gridDim
import Theorems.hex_8d.hex_bb.Thm_FullFormalization_refineAxis_eq_of_lt

open scoped Gradient RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FullFormalization

/-! ### The dimension of Theorem B (source (23.1)) -/









/-! ### The coordinate unit vectors and the probes -/









































/-! ### The opening (source lines 2565-2572) -/



















/-! ### The refinement loop (source lines 2579-2585) -/

























/-! ### The run -/

















namespace GridRefine











end GridRefine

end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false

theorem FullFormalization.refineCandidate_apply_of_ge (N s : ℕ) (hs : s < N) (b : GridSpace N)
    (j : Fin (gridDim N)) (hj : N ≤ j.val) : refineCandidate (gridDim N) b s j = b j := by sorry

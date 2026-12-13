-- Prove2me | Theorems.hex_09.hex_28.Thm_ElliottHalberstam_norm_cpowPrim_succ_sub_le
-- name    : ElliottHalberstam.norm_cpowPrim_succ_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:54:43.528475+00:00
-- url     : https://prove2.me/theorems/0928489b-be69-5a81-aca5-b2aa88109570
-- title:
--   n^{−s} is within |s|/n² of ∫ₙ^{n+1} u^{−s} du
-- statement:
--   For $\mathrm{Re}\,s \ge 1$, $s \ne 1$ and $n \ge 1$,
--   $$\Big|\int_n^{n+1}u^{-s}\,du - n^{-s}\Big| \le \frac{|s|}{n^2},$$
--   the integral written as $F(n+1) - F(n)$ with $F(u) = u^{1-s}/(1-s)$ (`cpowPrim`).
--
--   _Role:_ compares partial sums of $\sum n^{-s}$ with integrals.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L455-L481

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_cpowPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by sorry

-- Prove2me | Theorems.hex_40.hex_75.Thm_StrictBoundedRuns_run_B_dvd
-- name    : StrictBoundedRuns.run_B_dvd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T17:33:27.363674+00:00
-- url     : https://prove2.me/theorems/4075e4cf-f512-52b4-bd40-3a2fd0d2b9a7
-- title:
--   A B-run of length k ends at a state with 3^(10k) | 6487 y - 5103
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word is successful from $x$ (`Successful`) when every letter is allowed along its walk (`walk`). An $A$-run of length $k$ is the word $A^k$, a $B$-run is $B^k$.
--
--   **Theorem.** If the run $B^k$ is successful from the natural number $x$ and ends at $y$, then
--
--   $$3^{10k}\ \Big|\ 6487\,y-5103 \quad\text{in } \mathbb Z .$$
--
--   The shifted coordinate $6487x-5103$ is multiplied exactly by $3^{10}/2^{16}$ at every $B$ step, so integrality of the start forces the end to carry the full power of $3$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR17.lean, sha256 9abab655c3ea1ad86dfddfb510a0e5cc1c2fde0d66ee5a6280af15b44c5eb428. Original formalization of this contribution; no external source. Theorem run_B_dvd.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns

theorem run_B_dvd (k x : ℕ)
    (h : Successful (List.replicate k Letter.B) x) :
    (3 : ℤ) ^ (10 * k) ∣
      6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103 := by sorry

end StrictBoundedRuns

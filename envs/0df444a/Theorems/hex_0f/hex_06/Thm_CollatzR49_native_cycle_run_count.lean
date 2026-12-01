-- Prove2me | Theorems.hex_0f.hex_06.Thm_CollatzR49_native_cycle_run_count
-- name    : CollatzR49.native_cycle_run_count
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-01T01:07:03.514663+00:00
-- url     : https://prove2.me/theorems/0f06ed45-751c-5853-82a9-d50d328ac6fe
-- title:
--   Native Collatz cycles: Run-pair bound in terms of the binary clock
-- statement:
--   In the normalized frozen-gap Collatz section, a native cycle is a nonempty closed path of the two allowed guarded affine steps. Write $K$ and $p$ for the binary and odd clocks and $r$ for the number of cyclic transitions from the first step type to the second. Put $u=7\log_2(3)/11$, $v=16/(10\log_2(3))$, and $\kappa=\log(u)\log(v)/(\log(u)+\log(v))$.
--
--   The cycle satisfies $$\frac{K}{449\exp(\kappa r)}<101+75\log_2(7K/11)+\log_2(35r/695).$$
-- source:
--   Collatz frontier, signed native run-count interface §0 (native_cycle_run_count), https://github.com/xiangyazi24/collatz-frontier/blob/0a0ac1feaf89bb717db17d3e94d105dd0690552f/research/dot/collatz-strict-core/r49/STATEMENTS.md

import Definitions.hex_1d.hex_59.Def_CollatzR49NativeEnvelopeCompilerProbe

open CollatzR49PhaseOneCompilerProbeR2.FrozenGap CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem CollatzR49.native_cycle_run_count {w : List Gap} (h : NativeCycle w) :
    (binaryClock w : ℝ) /
      (449 * Real.exp (kappa * (runPairCount w : ℝ))) <
    101 + 75 * log2 (7 * (binaryClock w : ℝ) / 11) +
      log2 (35 * (runPairCount w : ℝ) / 695) := by sorry

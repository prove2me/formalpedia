-- Prove2me | Theorems.hex_3c.hex_79.Thm_ssc_tm_framed_segment
-- name    : ssc_tm_framed_segment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:46.7147+00:00
-- url     : https://prove2.me/theorems/3c793c36-6de7-5a97-b26e-97a5fbd6deec
-- title:
--   A translated subroutine preserves the rest of the tape with the same transition count
-- statement:
--   Every bounded segment of a deterministic single-tape TM also runs on an arbitrary surrounding tape that matches the callee interval. It has exactly the same length and changes no outside cell.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A and external D.1, machine subroutines

import Definitions.hex_a1.hex_8b.Def_SscTapeInterval

theorem ssc_tm_framed_segment {q t : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) (start : Ssc.Cfg q × ℤ) (agrees : Ssc.SameInterval base lo hi x start) :
    ∃ finish : Ssc.Cfg q × ℤ, Ssc.Segment M (lo+base) (hi+base) start t finish ∧
      Ssc.SameInterval base lo hi y finish ∧
      ∀ i : ℤ, (i < lo + base ∨ hi + base < i) → Ssc.cell finish i=Ssc.cell start i := by sorry

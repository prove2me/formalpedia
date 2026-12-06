-- Prove2me | Theorems.hex_0d.hex_47.Thm_ssc_tm_track_run
-- name    : ssc_tm_track_run
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.613485+00:00
-- url     : https://prove2.me/theorems/0d4798a9-6654-5a12-adac-fa17ee892dbd
-- title:
--   A protected work track on one deterministic tape
-- statement:
--   A t-transition computation can run on every other cell of the same four-symbol tape in between t and 2t real transitions, within the doubled tape interval. It returns the same control and work symbols and preserves every cell of the other track.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Computation model, protected work tape

import Definitions.hex_de.hex_08.Def_SscTrack

theorem ssc_tm_track_run {q t : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) (start : Ssc.Cfg (Ssc.trackStates q) × ℤ)
    (prepared : Ssc.OnTrack base lo hi x start) :
    ∃ (n : ℕ) (finish : Ssc.Cfg (Ssc.trackStates q) × ℤ), t≤n ∧ n≤2*t ∧
      Ssc.Segment (Ssc.trackMachine M) (base+2*lo) (base+2*hi) start n finish ∧
      Ssc.OnTrack base lo hi y finish ∧
      (Turing.TM0.step M y.1=none → Turing.TM0.step (Ssc.trackMachine M) finish.1=none) ∧
      ∀ i : ℤ, Ssc.cell finish (base+2*i+1)=Ssc.cell start (base+2*i+1) := by sorry

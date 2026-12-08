-- Prove2me | Theorems.hex_0a.hex_13.Thm_Prove2MeCheckerboardColdSpots_universal_cold_spots
-- name    : Prove2MeCheckerboardColdSpots.universal_cold_spots
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:57.549087+00:00
-- url     : https://prove2.me/theorems/0a13ec39-6ae3-57a4-8827-5ff6a9316fcd
-- title:
--   Deep-hole characterization for both checkerboard families
-- statement:
--   For every n≥3, every positive Gaussian scale, and both Dₙ and Dₙ*, the global minimizers of the Gaussian lattice sum are precisely the points maximizing the squared distance to the lattice. [Original source](https://doi.org/10.1007/s00365-019-09494-x) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/betermin-fcc-bcc-cold-spots/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/betermin-fcc-bcc-cold-spots/AUDIT.md)
-- source:
--   Laurent Bétermin, Minimal Soft Lattice Theta Functions, Remark 5.10, https://doi.org/10.1007/s00365-019-09494-x

import Definitions.hex_34.hex_05.Def_Prove2MeCheckerboardColdSpots

open Prove2MeCheckerboardColdSpots

open scoped BigOperators

theorem Prove2MeCheckerboardColdSpots.universal_cold_spots (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a)
    (z : Coordinates n) :
    (ColdSpot (checkerboard n) a z ↔ DeepHole (checkerboard n) z) ∧
    (ColdSpot (dualCheckerboard n) a z ↔ DeepHole (dualCheckerboard n) z) := by sorry

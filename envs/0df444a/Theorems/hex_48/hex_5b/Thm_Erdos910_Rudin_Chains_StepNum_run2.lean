-- Prove2me | Theorems.hex_48.hex_5b.Thm_Erdos910_Rudin_Chains_StepNum_run2
-- name    : Erdos910.Rudin.Chains.StepNum.run2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:57.033976+00:00
-- url     : https://prove2.me/theorems/485b3687-1541-5956-b592-eb9920b1f540
-- title:
--   The returning lane comes from the right run
-- statement:
--   Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. If $x$ lies in a run of the old strip, then
--   $$u + 2k + 1 - xN \in [m' + 1, L' - 1],$$
--   where $L'$ and $m'$ are the length and middle link of the new strip.
--
--   _Role:_ bookkeeping for the step map.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L150-L162

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.run2 {x : ℝ} (hx : Good L m x) :
    u + 2 * k + 1 - x * N ∈ Icc ((m' : ℝ) + 1) ((L' : ℝ) - 1) := by sorry

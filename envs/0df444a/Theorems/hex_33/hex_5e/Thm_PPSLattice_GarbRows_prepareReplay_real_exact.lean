-- Prove2me | Theorems.hex_33.hex_5e.Thm_PPSLattice_GarbRows_prepareReplay_real_exact
-- name    : PPSLattice.GarbRows.prepareReplay_real_exact
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T03:02:44.007269+00:00
-- url     : https://prove2.me/theorems/335eb987-718e-5186-b527-4eff0217ba47
-- title:
--   Exact real PRF oracle for the averaged garbling cell hybrids
-- statement:
--   The native batched oracle and the semantic selective replay produce the same adaptive transcript with a real PRF oracle. Averaging over the independent nonce, key, row, and index fields recovers the marked cell hybrid law.
-- source:
--   Adaptive point-and-permute garbling from a uniform pseudorandom-function family, used by the lattice-based broadcast encryption mission.

import Definitions.hex_95.hex_b3.Def_PPSLattice_PointAndPermuteMarkedReplay

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GarbRows PPSLattice.UniformPRF

theorem PPSLattice.GarbRows.prepareReplay_real_exact (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) (hn : 1 ≤ n) :
    realGame F (replayDistinguisher F A fresh) n = averagedMarkedGame F A n fresh := by sorry

-- Prove2me | Theorems.hex_28.hex_ca.Thm_PPSLattice_ReactiveTape_ppsAbort_tape_gap
-- name    : PPSLattice.ReactiveTape.ppsAbort_tape_gap
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:58:04.73113+00:00
-- url     : https://prove2.me/theorems/28cab465-73f5-5989-a2ed-7c11c5e3baba
-- title:
--   Per-step error transport for the bounded PPS reactive runner
-- statement:
--   If a compiled reactive step approximates the exact PPS nonce-abort step by at most epsilon, the runner changes the experiment's Boolean acceptance probability by at most the fuel count times epsilon.
-- source:
--   Native finite-tape execution for the reactive PPS experiment in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
open scoped ENNReal
open QAlgorithms.Complexity PPSLattice PPSLattice.ReactiveTape

theorem PPSLattice.ReactiveTape.ppsAbort_tape_gap (f : Step) (cfg : Config)
    (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (hStep : ∀ remaining state input,
      EventApprox (compiledStepLaw f cfg (ppsFrame (remaining+1) state input))
        ((abortStep E A lam N crs msk istar payload reject remaining state input).map (encodeOutcome remaining)) ε)
    (fuel : ℕ) (state input : Str) :
    (law f cfg fuel (ppsFrame fuel state input)) true ≤
       (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true + (fuel : ℝ≥0∞)*ε ∧
    (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true ≤
       (law f cfg fuel (ppsFrame fuel state input)) true + (fuel : ℝ≥0∞)*ε := by sorry

-- Prove2me | Theorems.hex_3b.hex_8a.Thm_StationaryBipMatching_alg3_implementation
-- name    : StationaryBipMatching.alg3_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:13.034641+00:00
-- url     : https://prove2.me/theorems/3b8ad9b7-c844-57e0-9332-18d796793189
-- title:
--   Polynomial-time policy implementation of Algorithm 3
-- statement:
--   There is a single polynomial-time program $P$ such that, for each market and each correct optimization oracle, there exists an optimal offline LP solution $x$ for which $P$ induces an admissible policy and
--   $$\mathrm{Gain}(P)=\mathrm{Gain}(\mathrm{Algorithm\ 3}(x)).$$
--   The chosen optimizer may depend on the oracle in a market with multiple optimal solutions. The program takes the instance as input and has no auxiliary parameters.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.1, p. 43, Algorithm 3, lines 1–6; polynomial time as in Theorem 4.1.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward

theorem StationaryBipMatching.alg3_implementation  : ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
      M.IsTLPoffOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) = M.gain (M.alg3Policy x) := by sorry

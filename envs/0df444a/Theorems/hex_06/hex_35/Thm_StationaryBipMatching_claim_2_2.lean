-- Prove2me | Theorems.hex_06.hex_35.Thm_StationaryBipMatching_claim_2_2
-- name    : StationaryBipMatching.claim_2_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:32.736308+00:00
-- url     : https://prove2.me/theorems/06354ba0-880a-513c-a60a-505804118a7e
-- title:
--   Claim 2.2 — (TLPon) is polynomial-time solvable
-- statement:
--   (TLPon) is polynomial-time solvable: one program computes, for every instance with $m$ offline and $k$ online types, an optimal solution of (TLPon) within $C(m+k+1)^d$ steps, each run of its separation routine also within that budget, for every correct optimisation oracle.
--
--   Differences from the source:
--   - reading: "polynomial-time solvable" (no computation model is fixed) → a real-RAM program (exact arithmetic, exp, a convex-optimisation oracle over a separation routine that must be a valid separation oracle) halting within C·(m+k+1)^d steps with an exact optimal solution in memory, for every oracle; reason: (TLPon) has exp coefficients and 2^|I| constraints and is solved through a separation oracle (Appendix C.2), i.e. in the Grötschel–Lovász–Schrijver oracle model
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.2, p. 5

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Claim 2.2** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.2, p. 5). (TLPon) is polynomial-time solvable.

Formalization Note: one real-RAM program (exact arithmetic, `exp`, and a convex-optimisation
oracle over a separation routine, `Def_StationaryBipMatching_RealRAM`) that, for every correct
oracle and every instance, halts within `C·(m + k + 1)^d` main steps (each run of its separation
routine also within that budget) and leaves an optimal solution of (TLPon) in memory
(`x_{i,j}` at `i·k + j`, `x_{i,a}` at `m·k + i`). The separation routine must be a valid strong
separation oracle for the set it accepts, so the polynomial bound on it is the content of the
claim (Appendix C.2, p. 30). -/
theorem claim_2_2 : ∃ (P : Program) (C d : ℕ), ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k),
    ∃ t n, run O P (C * (m + k + 1) ^ d) (C * (m + k + 1) ^ d) (lpInput M) = some (t, n) ∧
      M.IsTLPonOptimal (decodeLP m k t) := by sorry

end StationaryBipMatching

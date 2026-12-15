-- Prove2me | Theorems.hex_3c.hex_63.Thm_TCS500_Atlas_blocked_refutation_clause_count_compression
-- name    : TCS500.Atlas.blocked_refutation_clause_count_compression
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:44:41.724593+00:00
-- url     : https://prove2.me/theorems/3c63a704-32f7-5357-b763-d6c9df0265e5
-- title:
--   Cubic bit-length normalization for blocked-clause refutations
-- statement:
--   For each surviving added clause, enumerate both polarities over the retained list and select the ones occurring in the old clause. This bounds its width by twice the length of the retained list, even if the old clause repeated literals arbitrarily often. Leave input identifiers fixed and give other retained variables distinct indices above the input range. The retained list has length at most N+t, and the new identifiers have logarithms at most N+t+2. Counting signs, unary length headers, binary payloads and both list counts in the published encoder gives at most 32(N+t+1)^3 bits and at most t added clauses. This is an existence bound on certificate length. The proof places no bound on the time to find the original refutation.
-- source:
--   Supporting construction for the positive direction of Atlas TCS-0002, https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/More.lean. For the resolution and blocked-clause proof-system background see https://doi.org/10.4230/LIPIcs.ITCS.2023.101.

import Mathlib
import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker

open AtlasA AtlasCNFRefutation

theorem TCS500.Atlas.blocked_refutation_clause_count_compression (F T : CNF3) (ok : replay F T = true) :
    ∃ U : CNF3, replay F U = true ∧ U.length ≤ T.length ∧
      (cnfBytes U).length ≤ 32 * ((cnfBytes F).length + T.length + 1)^3 := by sorry

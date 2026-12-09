-- Prove2me | solution 1 for MobiusLadderKPowerCore.pell_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:23:52.810375+00:00
-- url     : https://prove2.me/submissions/790321ca-76b4-4bc2-bcc2-14ba03c93b44

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    pellLucas (m + 1) = pellLucas m + 2 * pell m ∧
    pell (m + 1) = pellLucas m + pell m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    constructor
    · change 2 * pellLucas (k + 1) + pellLucas k = pellLucas (k + 1) + 2 * pell (k + 1)
      omega
    · change 2 * pell (k + 1) + pell k = pellLucas (k + 1) + pell (k + 1)
      omega

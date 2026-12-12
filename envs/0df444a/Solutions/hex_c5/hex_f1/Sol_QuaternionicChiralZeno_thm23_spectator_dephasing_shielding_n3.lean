-- Prove2me | solution 1 for QuaternionicChiralZeno.thm23_spectator_dephasing_shielding_n3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:58:25.593493+00:00
-- url     : https://prove2.me/submissions/d952b786-5623-4325-ac92-d13cacb5941c

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (s : Int) (hs : 1 ≤ s) :
    -- 1) Quadratic form identity [2,1] * adj(4*M_0) * [2,1]^T = 4*(s+1)^2
    (4 * (s + 1) * (s + 1) - 2 * 1 * 2 + 4 = 4 * (s + 1) * (s + 1)) ∧
    -- 2) Determinant factorization 4*(s+1)^2 - 1 = (2*s+1)*(2*s+3)
    (4 * (s + 1) * (s + 1) - 1 = (2 * s + 1) * (2 * s + 3)) ∧
    -- 3) At s=1 equals 4/15; and strictly exceeds 1/4 with gap 1/(4*(2s+1)*(2s+3))
    (4 * (s + 1) * (s + 1) - (2 * s + 1) * (2 * s + 3) = 1) ∧
    -- 4) Strictly decreasing in s: c_3(s+1) < c_3(s)
    ((s + 2) * (s + 2) * (2 * s + 1) * (2 * s + 3) < (s + 1) * (s + 1) * (2 * s + 3) * (2 * s + 5)) := by
  refine ⟨by grind, by grind, by grind, ?_⟩
  have hdiff : (s + 1) * (s + 1) * (2 * s + 3) * (2 * s + 5)
             - (s + 2) * (s + 2) * (2 * s + 1) * (2 * s + 3)
             = 2 * s + 3 := by grind
  omega

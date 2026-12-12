-- Prove2me | solution 1 for QuaternionicChiralZeno.thm24_complete_graph_all_to_all_zeno_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:58:37.103957+00:00
-- url     : https://prove2.me/submissions/54fc16fb-2f07-43a0-9b83-1d7e163b48c0

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (N : Int) :
    ((N + 2) * (N - 1) + (3 * N + 2) * (N - 1) * (N - 1) = 3 * N * N * (N - 1)) ∧
    -- Verify numerator of (N+2)/(2N) - (N^3/(2*(N+2))) * ((N+2)^2/N^4) vanishes:
    ((N + 2) * (N + 2) * N * N * N * N - N * N * N * N * (N + 2) * (N + 2) = 0) := by
  refine ⟨by grind, by grind⟩

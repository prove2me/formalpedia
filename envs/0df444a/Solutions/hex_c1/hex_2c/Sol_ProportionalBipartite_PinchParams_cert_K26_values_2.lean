-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.cert_K26_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:46:39.952578+00:00
-- url     : https://prove2.me/submissions/a07e32a5-7808-451d-a4d4-5f38f95e5e83

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution :
    K26Params.a = 2 ∧ K26Params.b = 6 ∧ K26Params.k = 4 ∧
    K26Params.q = 2 ∧ K26Params.j0 = 1 ∧ K26Params.p = 3 := by
  decide

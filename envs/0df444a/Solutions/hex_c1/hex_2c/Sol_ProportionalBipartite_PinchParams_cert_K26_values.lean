-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.cert_K26_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:33.453667+00:00
-- url     : https://prove2.me/submissions/5cc26aec-97e1-4a50-800e-e3366b0cff6f

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution :
    K26Params.a = 2 ∧ K26Params.b = 6 ∧ K26Params.k = 4 ∧
    K26Params.q = 2 ∧ K26Params.j0 = 1 ∧ K26Params.p = 3 := by decide

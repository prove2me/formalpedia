-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.cert_K610_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:34.61458+00:00
-- url     : https://prove2.me/submissions/ac558559-4461-4dce-8e51-62780bdb9e5d

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution :
    K610Params.a = 6 ∧ K610Params.b = 10 ∧ K610Params.k = 8 ∧
    K610Params.q = 4 ∧ K610Params.j0 = 2 ∧ K610Params.p = 5 := by decide

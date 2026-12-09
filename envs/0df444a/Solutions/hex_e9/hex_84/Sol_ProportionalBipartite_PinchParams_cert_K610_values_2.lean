-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.cert_K610_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:47:13.76969+00:00
-- url     : https://prove2.me/submissions/bd991125-de75-4813-b938-ed5084e4d022

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution :
    K610Params.a = 6 ∧ K610Params.b = 10 ∧ K610Params.k = 8 ∧
    K610Params.q = 4 ∧ K610Params.j0 = 2 ∧ K610Params.p = 5 := by
  decide

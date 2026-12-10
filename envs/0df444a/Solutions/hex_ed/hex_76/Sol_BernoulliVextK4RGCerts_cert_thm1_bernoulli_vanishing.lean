-- Prove2me | solution 1 for BernoulliVextK4RGCerts.cert_thm1_bernoulli_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:27:44.40407+00:00
-- url     : https://prove2.me/submissions/dea8a418-fed2-4b0e-b60f-237646980b07

import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts

theorem solution :
    -- m=4: int_0^1 (1 - 6t + 6t^2) dt = 1 - 3 + 2 = 0 (3 = 1 + 2)
    -- m=6: int_0^1 (1 - 30t + 150t^2 - 240t^3 + 120t^4) dt = 1 - 15 + 50 - 60 + 24 = 0 (1+50+24 == 15+60)
    -- m=8: int_0^1 (1 - 126t + 1806t^2 - 8400t^3 + 16800t^4 - 15120t^5 + 5040t^6) dt
    --      = 1 - 63 + 602 - 2100 + 3360 - 2520 + 720 = 0 (1+602+3360+720 == 63+2100+2520)
    -- Double-trace: (1/8)*(1/2 - 1/3) = 1/48 <=> 1 * 48 == 8 * 6
    (1 + 2 == 3)
    && (1 + 50 + 24 == 15 + 60)
    && (1 + 602 + 3360 + 720 == 63 + 2100 + 2520)
    && (8 * 6 == 48) = true := by
  rfl

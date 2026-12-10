-- Prove2me | solution 1 for BernoulliVextK4RGCerts.cert_thm4_multiscale_weierstrass
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:28:35.923593+00:00
-- url     : https://prove2.me/submissions/a08010ba-36d7-48d6-b65b-bf5d3f7d98cb

import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts

theorem solution :
    -- 1/64 + 2/4 = 33/64; 1/256 + 1/16 = 17/256
    -- (1/3)*(33/64) + (1/2)*(17/256) = 11/64 + 17/512 = (88 + 17)/512 = 105/512
    -- 1 - 105/512 = 407/512 > 3/4 <=> 407 * 4 > 3 * 512 (1628 > 1536)
    (1 + 32 == 33)
    && (1 + 16 == 17)
    && (11 * 8 + 17 == 105)
    && (512 - 105 == 407)
    && Nat.blt (3 * 512) (407 * 4) = true := by
  rfl

-- Prove2me | solution 1 for BernoulliVextK4RGCerts.cert_thm2_cv_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:28:01.435707+00:00
-- url     : https://prove2.me/submissions/e77cafd5-4b8e-4d24-8a87-d0568596ac7a

import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts

theorem solution :
    (2 * 2 + 1 < 4 * 2)
    && (3 * 3 + 1 < 4 * 3)
    && checkAllNat 17 (fun i =>
      let N := i + 4
      N * N + 1 > 4 * N)
    && (4 * (4 * 4 + 1 - 4 * 4) == 4)
    && (5 * (5 * 5 + 1 - 4 * 5) == 30)
    && (6 * (6 * 6 + 1 - 4 * 6) == 78)
    && (7 * (7 * 7 + 1 - 4 * 7) == 154) = true := by
  rfl

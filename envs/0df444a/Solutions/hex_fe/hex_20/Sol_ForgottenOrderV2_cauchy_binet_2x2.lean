-- Prove2me | solution 1 for ForgottenOrderV2.cauchy_binet_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:32:56.10108+00:00
-- url     : https://prove2.me/submissions/f59d2931-b4a5-4eaf-92c6-522da5612b26

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) * (c1 * d1 + c2 * d2 + c3 * d3 + c4 * d4) -
    (a1 * d1 + a2 * d2 + a3 * d3 + a4 * d4) * (c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4) =
    (a1 * c2 - a2 * c1) * (b1 * d2 - b2 * d1) +
    (a1 * c3 - a3 * c1) * (b1 * d3 - b3 * d1) +
    (a1 * c4 - a4 * c1) * (b1 * d4 - b4 * d1) +
    (a2 * c3 - a3 * c2) * (b2 * d3 - b3 * d2) +
    (a2 * c4 - a4 * c2) * (b2 * d4 - b4 * d2) +
    (a3 * c4 - a4 * c3) * (b3 * d4 - b4 * d3) := by
  grind

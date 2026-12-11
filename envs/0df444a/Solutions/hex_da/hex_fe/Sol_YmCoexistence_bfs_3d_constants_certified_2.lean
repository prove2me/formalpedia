-- Prove2me | solution 2 for YmCoexistence.bfs_3d_constants_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:19:22.244153+00:00
-- url     : https://prove2.me/submissions/53f6bb7e-4939-4453-a09e-ebb598813fc3

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution :
    23092 * (8 ^ 8) < (9 ^ 9) * 1000 ∧
    (9 ^ 9) * 1000 < 23093 * (8 ^ 8) ∧
    1779 * (8 ^ 4) < (9 ^ 3) * 10000 ∧
    (9 ^ 3) * 10000 < 1780 * (8 ^ 4) := by
  decide

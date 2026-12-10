-- Prove2me | solution 1 for YmCoexistence.bfs_3d_constants_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:27:32.079628+00:00
-- url     : https://prove2.me/submissions/2429a963-e2bd-4edc-87f5-717ef9137351

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence
theorem solution :
    23092 * (8 ^ 8) < (9 ^ 9) * 1000 ∧
    (9 ^ 9) * 1000 < 23093 * (8 ^ 8) ∧
    1779 * (8 ^ 4) < (9 ^ 3) * 10000 ∧
    (9 ^ 3) * 10000 < 1780 * (8 ^ 4) := by decide +kernel

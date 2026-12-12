-- Prove2me | solution 1 for LovaszTriangleFree.g41_primal_certificate_exceeds_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:40:36.839036+00:00
-- url     : https://prove2.me/submissions/5a43bfcb-04b3-42df-8a05-69385ad2c793

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    49 + 100 = 149 ∧ 3 * 49 < 149 := by
  omega

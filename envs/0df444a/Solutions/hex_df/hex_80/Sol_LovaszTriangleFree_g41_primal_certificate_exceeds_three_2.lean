-- Prove2me | solution 2 for LovaszTriangleFree.g41_primal_certificate_exceeds_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:43:11.819231+00:00
-- url     : https://prove2.me/submissions/90ed6314-0d2c-4923-854b-4887219985a6

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    49 + 100 = 149 ∧ 3 * 49 < 149 := by
  omega

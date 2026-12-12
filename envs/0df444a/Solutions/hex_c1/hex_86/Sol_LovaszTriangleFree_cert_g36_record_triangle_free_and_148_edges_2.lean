-- Prove2me | solution 2 for LovaszTriangleFree.cert_g36_record_triangle_free_and_148_edges
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:48:36.780687+00:00
-- url     : https://prove2.me/submissions/5acc0918-68cd-4084-af3c-68c97c4f0061

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkG36TriangleFree = true := by
  decide

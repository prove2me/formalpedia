-- Prove2me | solution 1 for LovaszTriangleFree.cert_g36_record_triangle_free_and_148_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:44:21.018553+00:00
-- url     : https://prove2.me/submissions/744d15a2-685d-4fe7-b1e4-feefb4f41c66

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution : checkG36TriangleFree = true := by decide +kernel

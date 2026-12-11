-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.cert_bk_lagrange_all_d3to6_m2to7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:26:47.438214+00:00
-- url     : https://prove2.me/submissions/86ac78ee-2355-4a96-a402-af844f9c15bb

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution :
    ([3, 4, 5, 6].all (fun d => [2, 3, 4, 5, 6, 7].all (fun m => bkMatchesLagrange d m))) = true ∧
    ([2, 3, 4, 5, 6, 7].all (fun m => 4 * evalQm m 1 + 2 * binomNat (2 * m) m == 4 ^ m)) = true := by
  decide

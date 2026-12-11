-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.cert_qm_and_cdn_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:29:06.039108+00:00
-- url     : https://prove2.me/submissions/78ea3e89-567d-4449-b290-bb31b2c88326

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution :
    (evalQm 2 1 = 1 ∧ evalQm 3 1 = 6 ∧ evalQm 4 1 = 29 ∧
     evalQm 5 1 = 130 ∧ evalQm 6 1 = 562 ∧ evalQm 7 1 = 2380) ∧
    (3 * evalQm 5 3 = 810 ∧ 3 * evalQm 6 3 = 4218 ∧ 3 * evalQm 7 3 = 21210) ∧
    ([1, 3, 4, 5, 6].all (fun d => [1, 2, 3, 4, 5].all (fun n => 2 * (4 * (d - 1)) ^ n < d * (d * d) ^ n))) = true := by
  decide

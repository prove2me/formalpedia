-- Prove2me | solution 2 for LogRankBarrierSharp.benchmark_reciprocal_root_certs_part1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:01:33.877612+00:00
-- url     : https://prove2.me/submissions/3248eb89-ed48-4b78-a4d5-2cbd96517696

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsRecip1 := by
  unfold RootCertsRecip1; decide

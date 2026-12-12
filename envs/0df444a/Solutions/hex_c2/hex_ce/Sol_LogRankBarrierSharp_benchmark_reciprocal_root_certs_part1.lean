-- Prove2me | solution 1 for LogRankBarrierSharp.benchmark_reciprocal_root_certs_part1
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:56:54.547472+00:00
-- url     : https://prove2.me/submissions/4e011f20-d00e-4b72-a898-d834ebb9d800

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsRecip1 := by
  unfold RootCertsRecip1
  decide +kernel

-- Prove2me | solution 1 for LogRankBarrierSharp.r2_spectrum_orbit_sizes_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:57:39.674143+00:00
-- url     : https://prove2.me/submissions/14bacc6a-bb69-4501-9f5d-a0665a8cc4c5

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_ed.hex_85.Thm_LogRankBarrierSharp_allDistinct_map_of_inj
import Theorems.hex_b5.hex_53.Thm_LogRankBarrierSharp_scale2_inj
import Theorems.hex_1f.hex_3e.Thm_LogRankBarrierSharp_scale3_inj

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (N : Int) (hN : N ≠ 0) :
    (orbit6Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))).length = 6 ∧
    allDistinct (orbit6Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))) = true ∧
    (orbit8Base.map (fun v => (N * v.1, N * v.2))).length = 8 ∧
    allDistinct (orbit8Base.map (fun v => (N * v.1, N * v.2))) = true ∧
    (orbit12Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))).length = 12 ∧
    allDistinct (orbit12Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))) = true := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · exact allDistinct_map_of_inj _ (fun _ _ h => scale3_inj hN h) orbit6Base (by decide)
  · exact allDistinct_map_of_inj _ (fun _ _ h => scale2_inj hN h) orbit8Base (by decide)
  · exact allDistinct_map_of_inj _ (fun _ _ h => scale3_inj hN h) orbit12Base (by decide)

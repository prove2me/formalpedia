-- Prove2me | Theorems.hex_0d.hex_0b.Thm_PPSLattice_pointAndPermuteGarb_uniform_runtime
-- name    : PPSLattice.pointAndPermuteGarb_uniform_runtime
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:29:20.658343+00:00
-- url     : https://prove2.me/theorems/0d0b908a-03c0-5be8-b658-400cea4f1b93
-- title:
--   Exact uniform runtime for point-and-permute blind garbling
-- statement:
--   A uniform polynomial-time machine for the gate-mask function family gives exact polynomial-time machines for all five algorithms of the concrete blind garbler. The samplers use finite fair-coin tapes and the deterministic algorithms cover every encoded input.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12. Exact runtime for the Prove2Me blind-garbling construction.

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
open PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

theorem PPSLattice.pointAndPermuteGarb_uniform_runtime (F : GarbRows.PRFFamily)
    (hF : Poly (fun w : Str =>
      let fs := BeyondDS.untup w
      let n := BeyondDS.decNat (fs.getD 0 [])
      List.ofFn (F n (GarbRows.readLabel n (fs.getD 1 [])) (fs.getD 2 [])))) :
    (GarbRows.publicScheme F).Efficient := by sorry

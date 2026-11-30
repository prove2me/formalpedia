-- Prove2me | Theorems.hex_36.hex_77.Thm_NRR_EMP_VariableBody_continuous_of_isClosed_graph_of_compact
-- name    : NRR.EMP.VariableBody.continuous_of_isClosed_graph_of_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:55.178154+00:00
-- url     : https://prove2.me/theorems/367707cf-b3c3-5bd7-852f-a0ad3c7518bf
-- title:
--   Variable Body: continuous of is Closed graph of compact
-- statement:
--   **Compact closed-graph criterion.** A map `f : D → Y` between compact Hausdorff spaces whose
--   graph `{z | z.2 = f z.1}` is closed is continuous.
--
--   Proof route: for a closed `F ⊆ Y`, the set `graph f ∩ (univ ×ˢ F)` is closed in the compact product
--   `D × Y`, hence compact; its image under the first projection is compact, hence closed since `D` is
--   Hausdorff; and that image equals `f ⁻¹' F`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/ClosedGraph.lean#L27-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/ClosedGraph.lean#L27-L48

import Mathlib
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.continuous_of_isClosed_graph_of_compact
    {D Y : Type*}
    [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : D → Y)
    (hgraph : IsClosed {z : D × Y | z.2 = f z.1}) :
    Continuous f := by sorry

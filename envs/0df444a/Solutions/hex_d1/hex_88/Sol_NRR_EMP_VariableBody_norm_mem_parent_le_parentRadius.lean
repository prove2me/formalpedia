-- Prove2me | solution 1 for NRR.EMP.VariableBody.norm_mem_parent_le_parentRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:48:02.358522+00:00
-- url     : https://prove2.me/submissions/c7254f80-4656-483d-8051-a6d5d1c64c2d

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily

set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) {y : Plane} (hy : y ∈ (K : Set Plane)) :
    ‖y‖ ≤ parentRadius K :=
  (exists_parentRadius K).choose_spec.2 y hy
end NRR.EMP.VariableBody

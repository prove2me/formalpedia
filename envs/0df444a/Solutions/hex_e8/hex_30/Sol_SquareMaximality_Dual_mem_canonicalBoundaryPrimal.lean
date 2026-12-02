-- Prove2me | solution 1 for SquareMaximality.Dual.mem_canonicalBoundaryPrimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:17.75875+00:00
-- url     : https://prove2.me/submissions/e5dc3a7e-6293-4212-894b-82771a81d646

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.mem_toPrimalVertices



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point} {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ canonicalBoundaryPrimal R S A ↔
      finPoint p ∈
        Boundary.boundaryVacancies R S (Boundary.canonicalVacancies R S A) :=
  mem_toPrimalVertices (boundary_subset_grid R S A)
end SquareMaximality.Dual

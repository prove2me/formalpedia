-- Prove2me | solution 1 for SquareMaximality.Boundary.isBoundaryAttached_iff_of_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:02.347238+00:00
-- url     : https://prove2.me/submissions/8da1a8a6-27a3-436b-be98-84289b527be8

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Theorems.hex_6c.hex_44.Thm_SquareMaximality_Boundary_isBoundaryAttached_of_reachable

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    {p q : {z // z ∈ V}}
    (hpq : (kingGraph V).Reachable p q) :
    IsBoundaryAttached R S V p.1 ↔ IsBoundaryAttached R S V q.1 := by
  exact ⟨fun hp => isBoundaryAttached_of_reachable hp hpq,
    fun hq => isBoundaryAttached_of_reachable hq hpq.symm⟩
end SquareMaximality.Boundary

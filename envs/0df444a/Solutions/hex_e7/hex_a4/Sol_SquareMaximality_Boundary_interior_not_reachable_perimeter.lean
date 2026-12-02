-- Prove2me | solution 1 for SquareMaximality.Boundary.interior_not_reachable_perimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:02.85147+00:00
-- url     : https://prove2.me/submissions/7a33cbea-2a13-4d40-b047-372499f03ae0

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    {p : LatticePoint} (hp : p ∈ interiorVacancies R S V)
    {q : {z // z ∈ V}} (hqPerim : IsPerimeter R S q.1) :
    ¬(kingGraph V).Reachable ⟨p, (mem_interiorVacancies.mp hp).1⟩ q := by
  intro hpq
  exact (mem_interiorVacancies.mp hp).2
    ⟨(mem_interiorVacancies.mp hp).1, q, hqPerim, hpq⟩
end SquareMaximality.Boundary

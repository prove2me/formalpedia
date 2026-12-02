-- Prove2me | solution 1 for SquareMaximality.Dual.card_toPrimalVertices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:56.19972+00:00
-- url     : https://prove2.me/submissions/c851b0e5-9a94-4ea2-b94c-fbb999edc2ef

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Theorems.hex_73.hex_db.Thm_SquareMaximality_Dual_image_toPrimalVertices_finPoint
import Theorems.hex_ff.hex_4a.Thm_SquareMaximality_Dual_finPoint_injective


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (V : Finset Boundary.LatticePoint)
    (hV : V ⊆ Boundary.grid R S) :
    (toPrimalVertices R S V hV).card = V.card := by
  calc
    (toPrimalVertices R S V hV).card =
        ((toPrimalVertices R S V hV).image finPoint).card :=
      (Finset.card_image_of_injective _ finPoint_injective).symm
    _ = V.card := congrArg Finset.card
      (image_toPrimalVertices_finPoint R S V hV)
end SquareMaximality.Dual

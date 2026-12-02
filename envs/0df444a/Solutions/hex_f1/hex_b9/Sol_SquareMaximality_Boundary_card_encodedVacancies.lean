-- Prove2me | solution 1 for SquareMaximality.Boundary.card_encodedVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:46.021417+00:00
-- url     : https://prove2.me/submissions/d5113353-a224-469c-9b96-bface1cb6426

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Theorems.hex_21.hex_05.Thm_SquareMaximality_Boundary_ofNatPoint_injective
import Theorems.hex_94.hex_60.Thm_SquareMaximality_Boundary_image_encodedVacancies

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (A : Finset Point) :
    (encodedVacancies R S A).card =
      (rectangle 0 0 (R + 1) (S + 1) \ A).card := by
  rw [← image_encodedVacancies R S A]
  exact (Finset.card_image_of_injective _ ofNatPoint_injective).symm
end SquareMaximality.Boundary

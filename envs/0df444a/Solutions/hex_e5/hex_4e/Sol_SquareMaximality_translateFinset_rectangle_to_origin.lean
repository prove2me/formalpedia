-- Prove2me | solution 1 for SquareMaximality.translateFinset_rectangle_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:27.389082+00:00
-- url     : https://prove2.me/submissions/fe1f37d9-499c-4bf0-b2db-3ec85f0e6e57

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Theorems.hex_96.hex_b8.Thm_SquareMaximality_translateFinset_rectangle

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (a b : ℤ) (r s : ℕ) :
    translateFinset (-a) (-b) (rectangle a b r s) =
      rectangle 0 0 r s := by
  rw [translateFinset_rectangle]
  congr <;> omega
end SquareMaximality

-- Prove2me | solution 1 for SquareMaximality.Dual.finPoint_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:25:08.877477+00:00
-- url     : https://prove2.me/submissions/0301d8b6-37d6-48ea-bc86-2c4d73ca53e8

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution {r s : ℕ} :
    Function.Injective (finPoint (r := r) (s := s)) := by
  intro p q h
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg (fun z => z.1) h
  · exact congrArg (fun z => z.2) h
end SquareMaximality.Dual

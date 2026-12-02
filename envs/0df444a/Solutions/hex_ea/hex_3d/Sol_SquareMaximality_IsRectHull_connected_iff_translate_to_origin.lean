-- Prove2me | solution 1 for SquareMaximality.IsRectHull.connected_iff_translate_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:59.200429+00:00
-- url     : https://prove2.me/submissions/dffbb6fc-75a4-497b-b498-0c3beae701f6

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (_hHull : IsRectHull S a b r s) :
    (inducedGrid S).Connected ↔
      (inducedGrid (translateFinset (-a) (-b) S)).Connected :=
  (inducedGridTranslationIso (-a) (-b) S).connected_iff
end IsRectHull
end SquareMaximality

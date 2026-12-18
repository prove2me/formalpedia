-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25488
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:27.980589+00:00
-- url     : https://prove2.me/submissions/fe132e4c-b045-4fff-a054-6c7bd499905c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_6d.hex_bc.Thm_OAI_UniversalTensorSquare_sg10272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,4,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10272

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:17.490603+00:00
-- url     : https://prove2.me/submissions/d615e926-30e3-4d8c-bdf8-b2300dd58eb6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_b1.hex_63.Thm_OAI_UniversalTensorSquare_sg1015

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,6,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1015

end UniversalTensorSquare
end
end OAI

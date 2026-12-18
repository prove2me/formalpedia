-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40912
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:52.22417+00:00
-- url     : https://prove2.me/submissions/62960f63-ea65-4074-9e6f-76e0aaa2bba9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_0d.hex_22.Thm_OAI_UniversalTensorSquare_sg16399

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,7,7,5,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16399

end UniversalTensorSquare
end
end OAI

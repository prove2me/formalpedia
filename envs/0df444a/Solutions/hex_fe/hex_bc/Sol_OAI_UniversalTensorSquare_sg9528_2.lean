-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9528
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:22.233707+00:00
-- url     : https://prove2.me/submissions/2af5b08f-8586-4851-8354-bf3b6e4253f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI

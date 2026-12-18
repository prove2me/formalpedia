-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30644
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:26.82663+00:00
-- url     : https://prove2.me/submissions/ccc28e6d-36da-43f2-8c3e-107208e43faa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_9f.hex_2c.Thm_OAI_UniversalTensorSquare_sg9802

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,8,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9802

end UniversalTensorSquare
end
end OAI

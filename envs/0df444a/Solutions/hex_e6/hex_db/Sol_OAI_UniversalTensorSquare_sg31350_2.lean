-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31350
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:52.437827+00:00
-- url     : https://prove2.me/submissions/d8a97512-7235-40a8-96a1-a8cf69c42260

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_c9.hex_c6.Thm_OAI_UniversalTensorSquare_sg9845

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,2,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9845

end UniversalTensorSquare
end
end OAI

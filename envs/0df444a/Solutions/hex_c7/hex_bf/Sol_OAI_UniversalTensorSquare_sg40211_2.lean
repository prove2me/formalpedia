-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:42.243525+00:00
-- url     : https://prove2.me/submissions/329ce8a5-d288-428d-bdf8-c1969660c91b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_8d.hex_e3.Thm_OAI_UniversalTensorSquare_sg17720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,5,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17720

end UniversalTensorSquare
end
end OAI

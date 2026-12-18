-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33896
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:53.511975+00:00
-- url     : https://prove2.me/submissions/b99f5d8d-2af2-4507-8ac5-ed2ceb76a5a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_e9.Thm_OAI_UniversalTensorSquare_sg20739
import Theorems.hex_73.hex_5f.Thm_OAI_UniversalTensorSquare_sg16230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,4,4,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20739 _root_.OAI.UniversalTensorSquare.sg16230

end UniversalTensorSquare
end
end OAI

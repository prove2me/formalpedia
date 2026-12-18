-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:02.274596+00:00
-- url     : https://prove2.me/submissions/27b7322b-ab3c-42ea-956a-03f8d7df3da4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_fc.Thm_OAI_UniversalTensorSquare_sg19618
import Theorems.hex_95.hex_7a.Thm_OAI_UniversalTensorSquare_sg19321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,5,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19618 _root_.OAI.UniversalTensorSquare.sg19321

end UniversalTensorSquare
end
end OAI

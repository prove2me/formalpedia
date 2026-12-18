-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41838
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:12.297209+00:00
-- url     : https://prove2.me/submissions/2c4db315-9c1f-405b-b263-0c12f89ce2c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_3b.hex_4f.Thm_OAI_UniversalTensorSquare_sg17404

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,8,4,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17404

end UniversalTensorSquare
end
end OAI

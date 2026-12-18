-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41794
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:39.982481+00:00
-- url     : https://prove2.me/submissions/aca8a5f2-d1de-497f-aa55-af0ee280442e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_2a.hex_62.Thm_OAI_UniversalTensorSquare_sg15944

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,6,3,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15944

end UniversalTensorSquare
end
end OAI

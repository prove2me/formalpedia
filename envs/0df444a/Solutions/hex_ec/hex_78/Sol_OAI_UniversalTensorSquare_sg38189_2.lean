-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38189
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:07.964945+00:00
-- url     : https://prove2.me/submissions/44c42beb-18e9-4ce8-9ea9-6ab427ea1160

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_26.hex_69.Thm_OAI_UniversalTensorSquare_sg17229

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,7,6,5,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17229

end UniversalTensorSquare
end
end OAI

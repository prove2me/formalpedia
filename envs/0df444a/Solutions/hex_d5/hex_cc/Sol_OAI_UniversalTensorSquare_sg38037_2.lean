-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:50.955971+00:00
-- url     : https://prove2.me/submissions/4bea616b-6456-44fd-a3ee-8e6e94715c8d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_59.hex_90.Thm_OAI_UniversalTensorSquare_sg17224

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,5,5,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17224

end UniversalTensorSquare
end
end OAI

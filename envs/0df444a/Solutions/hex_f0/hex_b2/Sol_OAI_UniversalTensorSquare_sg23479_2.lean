-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23479
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:36.369422+00:00
-- url     : https://prove2.me/submissions/db81d5b6-ed17-4cfb-a588-d6a5669d479b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_3b.Thm_OAI_UniversalTensorSquare_sg7491
import Theorems.hex_a4.hex_52.Thm_OAI_UniversalTensorSquare_sg6230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,4,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7491 _root_.OAI.UniversalTensorSquare.sg6230

end UniversalTensorSquare
end
end OAI

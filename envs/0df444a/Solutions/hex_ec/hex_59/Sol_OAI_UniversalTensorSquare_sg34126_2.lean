-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34126
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:39.557118+00:00
-- url     : https://prove2.me/submissions/bc6a63ea-864d-47ed-b3a9-fe291a4c64e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_8e.hex_7a.Thm_OAI_UniversalTensorSquare_sg17337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,5,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17337

end UniversalTensorSquare
end
end OAI

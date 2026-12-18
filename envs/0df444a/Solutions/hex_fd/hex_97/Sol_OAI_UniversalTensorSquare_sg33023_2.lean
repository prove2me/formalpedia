-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.3656+00:00
-- url     : https://prove2.me/submissions/f28c1497-fcdd-4c1d-9ae9-de07c99349ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_bb.hex_4e.Thm_OAI_UniversalTensorSquare_sg18036

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,8,4,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18036

end UniversalTensorSquare
end
end OAI

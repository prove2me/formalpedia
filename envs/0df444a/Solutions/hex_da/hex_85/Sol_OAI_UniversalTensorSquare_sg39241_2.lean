-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39241
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:56.957066+00:00
-- url     : https://prove2.me/submissions/f31410d1-9ea1-4198-a942-17a054a55eb3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_17.hex_cc.Thm_OAI_UniversalTensorSquare_sg17693

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,5,4,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17693

end UniversalTensorSquare
end
end OAI

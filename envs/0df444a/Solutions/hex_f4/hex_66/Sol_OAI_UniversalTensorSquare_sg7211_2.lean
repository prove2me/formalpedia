-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:14.759302+00:00
-- url     : https://prove2.me/submissions/26f32f80-4361-4e43-859b-4340f7c28dec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_4c.Thm_OAI_UniversalTensorSquare_sg932
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [7,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg932 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI

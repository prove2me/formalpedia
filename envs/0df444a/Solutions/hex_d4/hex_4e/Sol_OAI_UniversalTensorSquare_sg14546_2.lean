-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14546
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.091488+00:00
-- url     : https://prove2.me/submissions/549ab836-7ffd-4f5f-bdf2-9a0c25cb656f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_76.hex_0a.Thm_OAI_UniversalTensorSquare_sg109
import Theorems.hex_7b.hex_f5.Thm_OAI_UniversalTensorSquare_sg7998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,1,1,1,1,1,1] [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg109 _root_.OAI.UniversalTensorSquare.sg7998

end UniversalTensorSquare
end
end OAI

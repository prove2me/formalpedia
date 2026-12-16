-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3422
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:58.029866+00:00
-- url     : https://prove2.me/submissions/cbc7a514-0664-4118-810c-fd1f2dbad584

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2] [4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg548 _root_.OAI.UniversalTensorSquare.sg67

end UniversalTensorSquare
end
end OAI

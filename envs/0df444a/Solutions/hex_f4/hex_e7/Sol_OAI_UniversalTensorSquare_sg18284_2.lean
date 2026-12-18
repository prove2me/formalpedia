-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18284
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.755059+00:00
-- url     : https://prove2.me/submissions/b52aaa82-02f1-4f46-bf39-7472816b25e7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_71.Thm_OAI_UniversalTensorSquare_sg3320
import Theorems.hex_29.hex_72.Thm_OAI_UniversalTensorSquare_sg4165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [4,4,3,3,3,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3320 _root_.OAI.UniversalTensorSquare.sg4165

end UniversalTensorSquare
end
end OAI

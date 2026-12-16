-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:37.323484+00:00
-- url     : https://prove2.me/submissions/607f6b5c-7cf5-46f1-a108-44fe41d9d670

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_40.hex_f5.Thm_OAI_UniversalTensorSquare_sg511

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [7,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg511

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28047
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:45.116131+00:00
-- url     : https://prove2.me/submissions/5125f5ee-8437-4772-a267-8b0b2204c6ea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_91.Thm_OAI_UniversalTensorSquare_sg564
import Theorems.hex_7b.hex_87.Thm_OAI_UniversalTensorSquare_sg21247

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg564 _root_.OAI.UniversalTensorSquare.sg21247

end UniversalTensorSquare
end
end OAI

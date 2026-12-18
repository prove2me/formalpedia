-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39163
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:44.908035+00:00
-- url     : https://prove2.me/submissions/5077e6f6-6602-4106-bd3a-a96c673ac728

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_8d.hex_e3.Thm_OAI_UniversalTensorSquare_sg17720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,7,6,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17720

end UniversalTensorSquare
end
end OAI

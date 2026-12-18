-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41258
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:07.992776+00:00
-- url     : https://prove2.me/submissions/9c693d7d-7b18-4919-b97b-54afde8d8598

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_7e.hex_69.Thm_OAI_UniversalTensorSquare_sg15867

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,7,5,5,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15867

end UniversalTensorSquare
end
end OAI

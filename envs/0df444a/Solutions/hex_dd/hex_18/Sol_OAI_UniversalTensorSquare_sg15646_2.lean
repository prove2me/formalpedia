-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15646
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.864286+00:00
-- url     : https://prove2.me/submissions/4f8a6b4b-bd65-4c7b-b629-39ccb5d5ef04

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_06.Thm_OAI_UniversalTensorSquare_sg4030
import Theorems.hex_54.hex_f8.Thm_OAI_UniversalTensorSquare_sg2702

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,3,2,2,1,1,1,1,1,1,1,1] [5,5,3,3,3,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4030 _root_.OAI.UniversalTensorSquare.sg2702

end UniversalTensorSquare
end
end OAI

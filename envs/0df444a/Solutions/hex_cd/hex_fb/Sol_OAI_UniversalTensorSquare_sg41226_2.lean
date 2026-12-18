-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41226
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:07.880098+00:00
-- url     : https://prove2.me/submissions/529d2948-32ee-45e8-93d6-486ce44d4c55

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_42.hex_fd.Thm_OAI_UniversalTensorSquare_sg15865

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,6,6,5,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15865

end UniversalTensorSquare
end
end OAI

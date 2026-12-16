-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2893
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:13.66761+00:00
-- url     : https://prove2.me/submissions/3eaf5e6c-81a1-47f5-a27a-f331ad549e97

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1] [4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI

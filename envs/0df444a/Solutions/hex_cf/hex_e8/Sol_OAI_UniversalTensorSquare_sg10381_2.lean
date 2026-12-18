-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10381
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:33.632392+00:00
-- url     : https://prove2.me/submissions/66078498-190b-4ba7-b023-ea0c49c6215c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6954

end UniversalTensorSquare
end
end OAI

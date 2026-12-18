-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:04.153521+00:00
-- url     : https://prove2.me/submissions/7961969f-e182-4cdc-a5b5-bf1c4e69ef02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_93.hex_c4.Thm_OAI_UniversalTensorSquare_sg10229

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10229

end UniversalTensorSquare
end
end OAI

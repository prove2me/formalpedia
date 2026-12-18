-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41960
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:27.479174+00:00
-- url     : https://prove2.me/submissions/fa6d76eb-b2cb-4921-9d38-ef57da1f74a5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_ff.hex_7e.Thm_OAI_UniversalTensorSquare_sg17736

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,7,7,6,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17736

end UniversalTensorSquare
end
end OAI

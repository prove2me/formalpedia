-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7228
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:33.310933+00:00
-- url     : https://prove2.me/submissions/178d477c-73b7-4ca4-ab8f-64f5858ac393

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_6a.Thm_OAI_UniversalTensorSquare_sg137
import Theorems.hex_d1.hex_3f.Thm_OAI_UniversalTensorSquare_sg2372

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [7,6,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg137 _root_.OAI.UniversalTensorSquare.sg2372

end UniversalTensorSquare
end
end OAI

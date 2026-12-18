-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23460
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:28.714574+00:00
-- url     : https://prove2.me/submissions/d0215351-d9d0-4bb4-8b94-f2f7256d4d72

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_17.hex_fd.Thm_OAI_UniversalTensorSquare_sg334
import Theorems.hex_e0.hex_0b.Thm_OAI_UniversalTensorSquare_sg14308

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,1,1] [3,3,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg334
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14308

end UniversalTensorSquare
end
end OAI

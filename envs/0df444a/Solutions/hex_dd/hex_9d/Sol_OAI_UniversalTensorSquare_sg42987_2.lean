-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42987
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:11.306563+00:00
-- url     : https://prove2.me/submissions/7aa7885a-bedd-414d-9b9c-2e60227417bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771
import Theorems.hex_94.hex_95.Thm_OAI_UniversalTensorSquare_sg12573

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,8,5,5,3,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [7,6,4,4,4,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg771
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12573

end UniversalTensorSquare
end
end OAI

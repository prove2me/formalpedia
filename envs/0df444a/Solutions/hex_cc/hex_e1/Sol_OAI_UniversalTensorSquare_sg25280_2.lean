-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25280
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:27.522485+00:00
-- url     : https://prove2.me/submissions/70d771c8-d484-4991-bed4-1585e00afc5c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_c2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8995

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,5,3,3,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [4,4,4,4,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8995

end UniversalTensorSquare
end
end OAI

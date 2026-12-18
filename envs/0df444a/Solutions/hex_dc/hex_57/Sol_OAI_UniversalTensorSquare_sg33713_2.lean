-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:40.29499+00:00
-- url     : https://prove2.me/submissions/1d5cf66b-7838-4fdd-8a6f-5a500983faf8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_e4.hex_30.Thm_OAI_UniversalTensorSquare_sg13721

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,7,4,3,2,2,2,2,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,3,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20511
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13721

end UniversalTensorSquare
end
end OAI

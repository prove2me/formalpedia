-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25277
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:20.019721+00:00
-- url     : https://prove2.me/submissions/bf17579c-3684-4059-9b29-ba718a032360

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_4d.hex_46.Thm_OAI_UniversalTensorSquare_sg8986

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,5,3,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [7,3,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5579 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8986

end UniversalTensorSquare
end
end OAI

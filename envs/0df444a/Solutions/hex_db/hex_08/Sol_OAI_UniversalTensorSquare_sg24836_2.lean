-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24836
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:16.836387+00:00
-- url     : https://prove2.me/submissions/2b49861e-2dc9-47dd-a874-dd57253f2638

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_38.hex_aa.Thm_OAI_UniversalTensorSquare_sg5858
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,4,4,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,2] [4,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg6
  have h34 : RowSquare [8,8,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,3,3,3,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5858 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI

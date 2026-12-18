-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24775
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:14.445515+00:00
-- url     : https://prove2.me/submissions/1a07773b-def0-4bb1-8a04-50d6c9b3eb91

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_31.hex_3d.Thm_OAI_UniversalTensorSquare_sg5495
import Theorems.hex_82.hex_55.Thm_OAI_UniversalTensorSquare_sg9263

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,3,3,2,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [8,5,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5495
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9263

end UniversalTensorSquare
end
end OAI

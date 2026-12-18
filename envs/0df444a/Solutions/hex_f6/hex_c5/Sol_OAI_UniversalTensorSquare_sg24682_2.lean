-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24682
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:01.618939+00:00
-- url     : https://prove2.me/submissions/ff1d3042-d2f3-41d8-9705-b4afed94be25

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_16.hex_fe.Thm_OAI_UniversalTensorSquare_sg5438
import Theorems.hex_76.hex_ef.Thm_OAI_UniversalTensorSquare_sg9240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,4,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,4,4,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5438
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9240

end UniversalTensorSquare
end
end OAI

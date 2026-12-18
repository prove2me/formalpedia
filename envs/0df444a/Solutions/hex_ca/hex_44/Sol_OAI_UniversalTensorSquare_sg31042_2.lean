-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.014508+00:00
-- url     : https://prove2.me/submissions/14c9adb0-4e27-4bee-b177-70b55e389c24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_50.hex_d5.Thm_OAI_UniversalTensorSquare_sg9732

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,4,3,3,3,2,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9732

end UniversalTensorSquare
end
end OAI

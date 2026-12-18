-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25106
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:48.893476+00:00
-- url     : https://prove2.me/submissions/d527cb80-16de-45dd-b453-bd3d09d37eae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_f0.hex_39.Thm_OAI_UniversalTensorSquare_sg5490
import Theorems.hex_76.hex_ef.Thm_OAI_UniversalTensorSquare_sg9240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,3,3,3,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [8,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5490
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9240

end UniversalTensorSquare
end
end OAI

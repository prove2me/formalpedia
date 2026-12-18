-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25177
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:33.939091+00:00
-- url     : https://prove2.me/submissions/4f002b9a-c1d6-4878-b7b5-45126131ef28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_13.hex_ed.Thm_OAI_UniversalTensorSquare_sg8400
import Theorems.hex_1f.hex_d0.Thm_OAI_UniversalTensorSquare_sg6922

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,2,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [8,6,2,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg8400
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6922

end UniversalTensorSquare
end
end OAI

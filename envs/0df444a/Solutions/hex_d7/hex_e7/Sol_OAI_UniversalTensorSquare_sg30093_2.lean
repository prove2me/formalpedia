-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30093
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:17.233487+00:00
-- url     : https://prove2.me/submissions/3e275fcd-f8e2-4f70-b88d-2e6003d9bb81

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_a8.hex_0f.Thm_OAI_UniversalTensorSquare_sg879
import Theorems.hex_d3.hex_a1.Thm_OAI_UniversalTensorSquare_sg15533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,4,4,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [4,3,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg879
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15533

end UniversalTensorSquare
end
end OAI

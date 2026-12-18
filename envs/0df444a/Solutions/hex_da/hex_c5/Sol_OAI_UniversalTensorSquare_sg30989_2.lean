-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30989
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.124612+00:00
-- url     : https://prove2.me/submissions/1e9b615e-d7d5-4ffe-b87b-732c998d383e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_03.hex_84.Thm_OAI_UniversalTensorSquare_sg15521

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [5,4,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg42
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15521

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:58.879439+00:00
-- url     : https://prove2.me/submissions/17a802a6-dbb3-4144-8a19-afabd5e4dad8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_f1.hex_d9.Thm_OAI_UniversalTensorSquare_sg10244

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,4,3,3,3,2,2,2] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [6,6,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10244

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26382
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:20.355476+00:00
-- url     : https://prove2.me/submissions/1e08063c-7e06-4c4e-a219-46dd9cd68c56

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_6b.hex_4a.Thm_OAI_UniversalTensorSquare_sg5488
import Theorems.hex_2c.hex_d1.Thm_OAI_UniversalTensorSquare_sg9169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,4,3,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [9,4,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5488
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9169

end UniversalTensorSquare
end
end OAI

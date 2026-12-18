-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26381
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:20.041972+00:00
-- url     : https://prove2.me/submissions/cdb6fb22-7fdf-410c-a9e8-66c94b9e694e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_6b.hex_4a.Thm_OAI_UniversalTensorSquare_sg5488
import Theorems.hex_2c.hex_d1.Thm_OAI_UniversalTensorSquare_sg9169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,4,3,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [10,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5488
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9169

end UniversalTensorSquare
end
end OAI

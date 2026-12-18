-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41654
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:49.544207+00:00
-- url     : https://prove2.me/submissions/b53aec9c-47b2-48b9-ae38-c7fb6b60af4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_0e.hex_b8.Thm_OAI_UniversalTensorSquare_sg14557
import Theorems.hex_a8.hex_e1.Thm_OAI_UniversalTensorSquare_sg20766

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,5,5,5,5,2,2,2,2,2,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [7,6,5,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14557
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20766

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20600
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:19.958896+00:00
-- url     : https://prove2.me/submissions/c2e65e92-bf38-45e6-ba11-5d4ac8c45896

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_0b.Thm_OAI_UniversalTensorSquare_sg435
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_10.hex_38.Thm_OAI_UniversalTensorSquare_sg6148

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,4,3,2,2,2,1,1] [10,4,3,3,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [8,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg435 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6148

end UniversalTensorSquare
end
end OAI

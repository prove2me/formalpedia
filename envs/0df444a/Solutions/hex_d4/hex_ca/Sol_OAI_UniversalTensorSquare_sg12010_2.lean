-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:06.110219+00:00
-- url     : https://prove2.me/submissions/097a36b5-d17b-4e9f-829a-240a6fc99469

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_15.hex_65.Thm_OAI_UniversalTensorSquare_sg112
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,6,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [9,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg112 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI

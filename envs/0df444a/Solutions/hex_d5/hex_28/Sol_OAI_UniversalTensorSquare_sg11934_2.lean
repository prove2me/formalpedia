-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11934
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:14.193952+00:00
-- url     : https://prove2.me/submissions/5f9cd0fd-9f26-4c30-9360-502863fa8bbc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_15.hex_65.Thm_OAI_UniversalTensorSquare_sg112
import Theorems.hex_33.hex_ee.Thm_OAI_UniversalTensorSquare_sg2048

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [7,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg112
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2048

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28969
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:49.668325+00:00
-- url     : https://prove2.me/submissions/c158a101-67ac-47f8-a980-76892f5b415e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_d1.hex_62.Thm_OAI_UniversalTensorSquare_sg6937
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,4,4,4,3,2,2,1,1] := by
  have h12 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,4,4,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6937
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8418

end UniversalTensorSquare
end
end OAI

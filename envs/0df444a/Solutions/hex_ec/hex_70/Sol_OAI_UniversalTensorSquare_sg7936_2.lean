-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7936
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:17.172481+00:00
-- url     : https://prove2.me/submissions/ed1d90d0-bc80-4b48-9bac-af04255765ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_df.hex_f5.Thm_OAI_UniversalTensorSquare_sg52
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [3,2,1,1,1] [6,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg52
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg1639

end UniversalTensorSquare
end
end OAI

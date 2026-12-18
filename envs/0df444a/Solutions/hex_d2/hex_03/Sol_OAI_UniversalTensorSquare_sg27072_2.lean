-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:15.196517+00:00
-- url     : https://prove2.me/submissions/29c7f4a3-7fe7-4c88-a223-e3cbf294ff53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_41.hex_3e.Thm_OAI_UniversalTensorSquare_sg5360
import Theorems.hex_94.hex_13.Thm_OAI_UniversalTensorSquare_sg10387

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,2,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [9,3,2,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5360
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10387

end UniversalTensorSquare
end
end OAI

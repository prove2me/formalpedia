-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3545
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:00.153962+00:00
-- url     : https://prove2.me/submissions/7b455ca8-7bfb-4e86-87c6-6e30e42b0127

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_91.Thm_OAI_UniversalTensorSquare_sg1750
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1,1] [5,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1750 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI

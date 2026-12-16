-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:15.842747+00:00
-- url     : https://prove2.me/submissions/7dd85f5c-0e83-4ac9-9ae6-3a3468806efe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1] [4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI

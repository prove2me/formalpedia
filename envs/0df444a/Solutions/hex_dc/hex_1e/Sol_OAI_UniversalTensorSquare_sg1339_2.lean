-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1339
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:46.956756+00:00
-- url     : https://prove2.me/submissions/769b4a45-9d46-43ca-95d1-e4d311fd1ded

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_55.hex_45.Thm_OAI_UniversalTensorSquare_sg525

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg525

end UniversalTensorSquare
end
end OAI

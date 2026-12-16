-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2507
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:08.18687+00:00
-- url     : https://prove2.me/submissions/5c09468f-aed9-4fb8-b5a4-2c01f56c2b38

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_d6.hex_8c.Thm_OAI_UniversalTensorSquare_sg728

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,3,2,1,1,1] [11,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg728

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4492
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:49.201405+00:00
-- url     : https://prove2.me/submissions/250a9ac3-e8fb-4112-aad2-e57d16bbff03

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1,1] [4,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI

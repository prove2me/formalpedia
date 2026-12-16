-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4734
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:51.822365+00:00
-- url     : https://prove2.me/submissions/00c5a327-46dc-428d-9f81-3c0edb135131

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,3,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI

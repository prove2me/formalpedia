-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5632
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:39.496555+00:00
-- url     : https://prove2.me/submissions/827640fa-21f0-4958-8319-c2bfbd94f348

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bf.hex_1c.Thm_OAI_UniversalTensorSquare_sg181
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1,1,1,1,1,1,1] [7,7,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg181 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI

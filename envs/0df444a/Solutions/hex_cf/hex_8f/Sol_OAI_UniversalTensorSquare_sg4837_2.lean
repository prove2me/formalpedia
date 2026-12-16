-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4837
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:54.064667+00:00
-- url     : https://prove2.me/submissions/dc5118eb-7916-4f18-a6d8-b5030f6a5455

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_01.hex_45.Thm_OAI_UniversalTensorSquare_sg1755

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1755

end UniversalTensorSquare
end
end OAI

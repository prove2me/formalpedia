-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21706
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:49.388478+00:00
-- url     : https://prove2.me/submissions/f9d923fa-0bc8-47d6-8e21-3b696df9f0dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_73.hex_48.Thm_OAI_UniversalTensorSquare_sg6790

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,5,5,4,4,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6790

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.374628+00:00
-- url     : https://prove2.me/submissions/5d0eacda-c6c4-410f-b6a1-b9a00a43fc42

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_a9.Thm_OAI_UniversalTensorSquare_sg2302
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,5,4,4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2302 _root_.OAI.UniversalTensorSquare.sg590

end UniversalTensorSquare
end
end OAI

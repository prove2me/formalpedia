-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35725
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:48.685523+00:00
-- url     : https://prove2.me/submissions/b7200d4c-a06a-4f48-a911-0fabb0bd6a2d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_49.hex_9f.Thm_OAI_UniversalTensorSquare_sg17268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,6,6,5,5,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17268

end UniversalTensorSquare
end
end OAI

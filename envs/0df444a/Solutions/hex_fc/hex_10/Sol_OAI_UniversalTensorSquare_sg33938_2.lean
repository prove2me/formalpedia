-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33938
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:54.094346+00:00
-- url     : https://prove2.me/submissions/a6c6b00f-1357-4d55-b4f4-ce2b7d957bd1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_65.hex_7f.Thm_OAI_UniversalTensorSquare_sg20355
import Theorems.hex_0e.hex_20.Thm_OAI_UniversalTensorSquare_sg18285

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,7,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20355 _root_.OAI.UniversalTensorSquare.sg18285

end UniversalTensorSquare
end
end OAI

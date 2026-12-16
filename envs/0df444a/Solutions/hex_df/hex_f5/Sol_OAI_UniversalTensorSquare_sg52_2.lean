-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:14.741184+00:00
-- url     : https://prove2.me/submissions/76e5976c-0fef-4a5a-a295-b128b0455efb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1,1] [4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg17

end UniversalTensorSquare
end
end OAI

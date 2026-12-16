-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:59.357848+00:00
-- url     : https://prove2.me/submissions/76f43a53-5894-4e81-9c0f-d11acb5f9fa4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_93.hex_36.Thm_OAI_UniversalTensorSquare_sg87

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [4,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg87

end UniversalTensorSquare
end
end OAI

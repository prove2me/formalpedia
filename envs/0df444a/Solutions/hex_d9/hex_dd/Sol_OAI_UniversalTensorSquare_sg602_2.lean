-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg602
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:19.64384+00:00
-- url     : https://prove2.me/submissions/71d1d797-65be-49b8-a5c8-b91c5f53a1c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1] [4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI

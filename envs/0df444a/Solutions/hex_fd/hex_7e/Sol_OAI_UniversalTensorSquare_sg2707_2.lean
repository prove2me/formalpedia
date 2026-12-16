-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2707
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:05.896485+00:00
-- url     : https://prove2.me/submissions/549efb9c-ed68-46a0-ac7b-0e63486a8fdc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_14.hex_3a.Thm_OAI_UniversalTensorSquare_sg46
import Theorems.hex_80.hex_97.Thm_OAI_UniversalTensorSquare_sg451

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg46 _root_.OAI.UniversalTensorSquare.sg451

end UniversalTensorSquare
end
end OAI

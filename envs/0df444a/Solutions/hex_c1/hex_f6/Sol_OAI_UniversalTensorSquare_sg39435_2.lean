-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39435
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:03.173822+00:00
-- url     : https://prove2.me/submissions/85a60e28-fecc-439d-a048-62d241a2df7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_52.hex_e5.Thm_OAI_UniversalTensorSquare_sg20860
import Theorems.hex_2a.hex_62.Thm_OAI_UniversalTensorSquare_sg15944

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,6,3,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20860 _root_.OAI.UniversalTensorSquare.sg15944

end UniversalTensorSquare
end
end OAI

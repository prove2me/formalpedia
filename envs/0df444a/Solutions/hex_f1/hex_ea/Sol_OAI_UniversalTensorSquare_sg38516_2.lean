-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38516
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:50.238964+00:00
-- url     : https://prove2.me/submissions/6c75b949-0c4e-4603-987b-0fb7f2856f3e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_b5.Thm_OAI_UniversalTensorSquare_sg18916
import Theorems.hex_c4.hex_a2.Thm_OAI_UniversalTensorSquare_sg19711

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,6,4,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18916 _root_.OAI.UniversalTensorSquare.sg19711

end UniversalTensorSquare
end
end OAI

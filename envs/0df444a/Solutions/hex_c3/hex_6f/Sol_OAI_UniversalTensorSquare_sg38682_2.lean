-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38682
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:36.929074+00:00
-- url     : https://prove2.me/submissions/1bfcee69-c07b-457b-93d0-120946c59782

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_76.hex_05.Thm_OAI_UniversalTensorSquare_sg17472

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,6,5,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17472

end UniversalTensorSquare
end
end OAI

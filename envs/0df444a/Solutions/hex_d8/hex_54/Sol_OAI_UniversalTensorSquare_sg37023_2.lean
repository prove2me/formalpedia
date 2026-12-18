-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:00.642784+00:00
-- url     : https://prove2.me/submissions/a1a76571-f7d7-445b-af40-7fe31c91a5f7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_3b.hex_4f.Thm_OAI_UniversalTensorSquare_sg17404

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17404

end UniversalTensorSquare
end
end OAI

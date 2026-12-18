-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43094
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:11.428506+00:00
-- url     : https://prove2.me/submissions/130bd129-925f-4e42-a40b-0e01a54f4176

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776
import Theorems.hex_c6.hex_1e.Thm_OAI_UniversalTensorSquare_sg12544

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,6,5,5,5,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [8,4,4,4,4,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg776
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12544

end UniversalTensorSquare
end
end OAI

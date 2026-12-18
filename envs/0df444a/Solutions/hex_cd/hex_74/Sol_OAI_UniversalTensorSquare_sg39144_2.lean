-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39144
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:44.626997+00:00
-- url     : https://prove2.me/submissions/b4576b69-a9f3-4bde-9c69-1d979733004d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_6b.hex_74.Thm_OAI_UniversalTensorSquare_sg17502

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,7,5,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17502

end UniversalTensorSquare
end
end OAI

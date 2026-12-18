-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39683
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:45.733095+00:00
-- url     : https://prove2.me/submissions/3e4f11e4-c7c0-41ee-b218-e1c3bf739d7a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_86.hex_89.Thm_OAI_UniversalTensorSquare_sg17540

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,6,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17540

end UniversalTensorSquare
end
end OAI

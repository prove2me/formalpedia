-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23690
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:17.579266+00:00
-- url     : https://prove2.me/submissions/82292e05-ba04-405c-961b-acae41299e0d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_3d.hex_87.Thm_OAI_UniversalTensorSquare_sg12932

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [7,7,7,7,7,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4747 _root_.OAI.UniversalTensorSquare.sg12932

end UniversalTensorSquare
end
end OAI

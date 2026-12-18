-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7921
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.940017+00:00
-- url     : https://prove2.me/submissions/6bc64d02-0547-444b-9f28-a3622be3399f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5e.hex_b1.Thm_OAI_UniversalTensorSquare_sg749
import Theorems.hex_c1.hex_30.Thm_OAI_UniversalTensorSquare_sg840

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [6,5,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg749 _root_.OAI.UniversalTensorSquare.sg840

end UniversalTensorSquare
end
end OAI

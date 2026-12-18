-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25255
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:27.405298+00:00
-- url     : https://prove2.me/submissions/01cea007-0fbb-4615-ba0a-f716f44a90db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_2e.Thm_OAI_UniversalTensorSquare_sg7453
import Theorems.hex_1c.hex_08.Thm_OAI_UniversalTensorSquare_sg11280

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7453 _root_.OAI.UniversalTensorSquare.sg11280

end UniversalTensorSquare
end
end OAI

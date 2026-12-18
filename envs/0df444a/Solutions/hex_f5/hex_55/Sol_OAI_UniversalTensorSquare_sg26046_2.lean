-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:52.719897+00:00
-- url     : https://prove2.me/submissions/b152a187-fc9f-4036-9461-99152dbeafa0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_fd.hex_8b.Thm_OAI_UniversalTensorSquare_sg9222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,4,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9222

end UniversalTensorSquare
end
end OAI

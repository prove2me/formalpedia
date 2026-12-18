-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7453
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:38.23073+00:00
-- url     : https://prove2.me/submissions/e676bbbb-7d36-4acc-be59-f41c48e85c35

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_17.hex_fd.Thm_OAI_UniversalTensorSquare_sg334
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1] [4,4,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg334 _root_.OAI.UniversalTensorSquare.sg1756

end UniversalTensorSquare
end
end OAI

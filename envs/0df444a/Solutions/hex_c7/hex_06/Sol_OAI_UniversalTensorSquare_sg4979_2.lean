-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4979
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.56761+00:00
-- url     : https://prove2.me/submissions/8dfa6f35-e34e-426d-b225-eae209675617

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_9f.Thm_OAI_UniversalTensorSquare_sg942
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,3,2] [4,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg942 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI

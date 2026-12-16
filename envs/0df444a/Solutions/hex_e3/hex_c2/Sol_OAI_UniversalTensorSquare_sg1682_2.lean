-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1682
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:53.660568+00:00
-- url     : https://prove2.me/submissions/cb002857-7ef2-457a-a200-0e4562d79d2b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_31.Thm_OAI_UniversalTensorSquare_sg122
import Theorems.hex_68.hex_98.Thm_OAI_UniversalTensorSquare_sg38

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,2,1,1] [1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg122 _root_.OAI.UniversalTensorSquare.sg38

end UniversalTensorSquare
end
end OAI

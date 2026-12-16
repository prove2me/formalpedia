-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6787
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:55.134008+00:00
-- url     : https://prove2.me/submissions/f4a2dd4d-cbdf-47dc-9000-bba84389d0e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI

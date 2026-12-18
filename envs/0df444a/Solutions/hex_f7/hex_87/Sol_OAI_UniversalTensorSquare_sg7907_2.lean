-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7907
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.81507+00:00
-- url     : https://prove2.me/submissions/098fe815-ace9-467e-82bd-645d028e50e7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [6,4,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg271 _root_.OAI.UniversalTensorSquare.sg1638

end UniversalTensorSquare
end
end OAI

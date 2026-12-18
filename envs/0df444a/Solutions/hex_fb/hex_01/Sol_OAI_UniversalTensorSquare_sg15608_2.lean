-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15608
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.645669+00:00
-- url     : https://prove2.me/submissions/fd0b8db5-bb1b-4f1a-83de-c31a7a044a7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_66.hex_18.Thm_OAI_UniversalTensorSquare_sg2626
import Theorems.hex_ab.hex_69.Thm_OAI_UniversalTensorSquare_sg4167

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,3,2,2,1,1,1,1,1,1,1] [3,3,3,3,3,3,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2626 _root_.OAI.UniversalTensorSquare.sg4167

end UniversalTensorSquare
end
end OAI

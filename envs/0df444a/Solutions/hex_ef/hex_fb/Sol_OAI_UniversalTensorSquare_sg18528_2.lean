-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18528
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.052517+00:00
-- url     : https://prove2.me/submissions/4498babf-085e-4db8-8c79-c7f5cf0ced6a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Theorems.hex_0b.hex_61.Thm_OAI_UniversalTensorSquare_sg8043

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [9,7,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg841 _root_.OAI.UniversalTensorSquare.sg8043

end UniversalTensorSquare
end
end OAI

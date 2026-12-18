-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24343
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:07.143072+00:00
-- url     : https://prove2.me/submissions/dfe8143c-0c42-4088-bd42-466d660d0302

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,4,4,3,3,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,4,4,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5236 _root_.OAI.UniversalTensorSquare.sg33
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6915

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.607025+00:00
-- url     : https://prove2.me/submissions/a7500ee2-a07c-417e-8db3-fd033a4136a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bc.hex_35.Thm_OAI_UniversalTensorSquare_sg8905
import Theorems.hex_cc.hex_53.Thm_OAI_UniversalTensorSquare_sg490
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,6,5,4,3,2,2,2,1,1] := by
  have h12 : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [9,5,5,5,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8905 _root_.OAI.UniversalTensorSquare.sg490
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20316

end UniversalTensorSquare
end
end OAI

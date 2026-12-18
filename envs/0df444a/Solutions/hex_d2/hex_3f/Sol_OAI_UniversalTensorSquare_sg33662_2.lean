-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33662
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:21.361242+00:00
-- url     : https://prove2.me/submissions/8c40ad9c-3bfe-4566-ab3e-8d648dd44e24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_93.hex_b8.Thm_OAI_UniversalTensorSquare_sg17188

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,8,8,8,5,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17188

end UniversalTensorSquare
end
end OAI

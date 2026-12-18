-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32233
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:15.510677+00:00
-- url     : https://prove2.me/submissions/72cc1063-e05c-4255-803c-449ea28b8aee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649
import Theorems.hex_38.hex_ae.Thm_OAI_UniversalTensorSquare_sg16654

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,9,9,9,3,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20649 _root_.OAI.UniversalTensorSquare.sg16654

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23716
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:17.528891+00:00
-- url     : https://prove2.me/submissions/1df20a82-0b55-4dc7-8c0a-ed51b07413ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_a0.hex_e4.Thm_OAI_UniversalTensorSquare_sg9688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,4,4,4,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9688

end UniversalTensorSquare
end
end OAI

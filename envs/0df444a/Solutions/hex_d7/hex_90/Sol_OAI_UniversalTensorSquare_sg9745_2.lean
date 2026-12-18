-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9745
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:56.848726+00:00
-- url     : https://prove2.me/submissions/7e05ccbc-c8ba-42bd-a705-27cc5dc5fc00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI

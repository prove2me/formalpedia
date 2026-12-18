-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30184
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:47.769625+00:00
-- url     : https://prove2.me/submissions/81f1531f-56f2-488c-a3fa-510dcd7426e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2d.hex_82.Thm_OAI_UniversalTensorSquare_sg12686
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,4,3,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12686 _root_.OAI.UniversalTensorSquare.sg5275

end UniversalTensorSquare
end
end OAI

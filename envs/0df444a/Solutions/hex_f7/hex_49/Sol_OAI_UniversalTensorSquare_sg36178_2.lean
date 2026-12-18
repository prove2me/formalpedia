-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36178
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:42.074244+00:00
-- url     : https://prove2.me/submissions/149d20d6-6e50-47ba-8165-b4bf782b7188

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_17.hex_cc.Thm_OAI_UniversalTensorSquare_sg17693

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,6,6,4,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17693

end UniversalTensorSquare
end
end OAI

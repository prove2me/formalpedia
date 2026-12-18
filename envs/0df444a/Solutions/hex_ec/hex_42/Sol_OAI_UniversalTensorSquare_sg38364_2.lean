-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38364
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:39.882011+00:00
-- url     : https://prove2.me/submissions/5fefdae0-cad6-4bb4-aab1-63792c8d17cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_df.hex_84.Thm_OAI_UniversalTensorSquare_sg16286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,8,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16286

end UniversalTensorSquare
end
end OAI

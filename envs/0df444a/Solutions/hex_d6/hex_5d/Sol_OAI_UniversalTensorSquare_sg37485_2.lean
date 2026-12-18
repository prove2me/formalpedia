-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37485
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:51.276894+00:00
-- url     : https://prove2.me/submissions/eefbacae-b359-452d-84b4-b22b390fd19b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_4a.hex_7a.Thm_OAI_UniversalTensorSquare_sg19799

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,8,4,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19799

end UniversalTensorSquare
end
end OAI

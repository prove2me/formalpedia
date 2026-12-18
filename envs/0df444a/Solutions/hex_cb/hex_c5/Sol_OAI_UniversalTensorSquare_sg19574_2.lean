-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19574
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.882409+00:00
-- url     : https://prove2.me/submissions/80abdfa7-44a3-4fde-b13d-e2a0dd0fa823

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_ab.Thm_OAI_UniversalTensorSquare_sg12669
import Theorems.hex_97.hex_65.Thm_OAI_UniversalTensorSquare_sg103

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,3,2,2,2,2,2,2,1,1] [8,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12669 _root_.OAI.UniversalTensorSquare.sg103

end UniversalTensorSquare
end
end OAI

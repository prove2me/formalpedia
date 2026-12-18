-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38851
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:52.27148+00:00
-- url     : https://prove2.me/submissions/11c7946d-958c-4637-9e8f-46c161be7cc7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_d8.hex_6c.Thm_OAI_UniversalTensorSquare_sg17480

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,6,5,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17480

end UniversalTensorSquare
end
end OAI

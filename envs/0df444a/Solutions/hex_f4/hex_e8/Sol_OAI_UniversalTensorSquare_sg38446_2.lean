-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38446
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:42.531335+00:00
-- url     : https://prove2.me/submissions/da66fff8-2a2c-4b4f-86df-31198646d856

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_8b.hex_2e.Thm_OAI_UniversalTensorSquare_sg17455

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,5,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17455

end UniversalTensorSquare
end
end OAI

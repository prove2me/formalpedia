-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43205
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:55.68823+00:00
-- url     : https://prove2.me/submissions/db9f7c2c-cb33-4faf-a237-4b04090cea8d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_4e.hex_3b.Thm_OAI_UniversalTensorSquare_sg20306

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,10,6,6,6,6,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg20306

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:42.072509+00:00
-- url     : https://prove2.me/submissions/5b849a26-6b9f-4dd9-9180-c2a30bfc751f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_7e.hex_4a.Thm_OAI_UniversalTensorSquare_sg17735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,7,5,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17735

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11990
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:02.621674+00:00
-- url     : https://prove2.me/submissions/f73b6bce-3d82-4d6e-b124-278cf77bacca

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_e6.Thm_OAI_UniversalTensorSquare_sg816
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg816 _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI

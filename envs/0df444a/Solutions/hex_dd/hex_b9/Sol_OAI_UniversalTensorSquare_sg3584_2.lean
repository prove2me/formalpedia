-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3584
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:34.214883+00:00
-- url     : https://prove2.me/submissions/e3707e73-85ed-4235-9190-c2bcaa1a8aac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,1,1,1,1] [4,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg1762

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4834
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:54.065122+00:00
-- url     : https://prove2.me/submissions/9d422dcb-f98d-4149-9e03-0722ad258e1e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI

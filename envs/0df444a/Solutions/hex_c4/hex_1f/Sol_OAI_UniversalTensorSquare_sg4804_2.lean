-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4804
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:47.516216+00:00
-- url     : https://prove2.me/submissions/ab699011-9325-45bf-83ec-18ae0ccaf444

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_25.hex_64.Thm_OAI_UniversalTensorSquare_sg54

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,3,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [3,3,3,2] (by decide)) _root_.OAI.UniversalTensorSquare.sg54

end UniversalTensorSquare
end
end OAI

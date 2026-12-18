-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13166
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:54.584491+00:00
-- url     : https://prove2.me/submissions/1dae732b-833e-4493-a826-82802731905e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638
import Theorems.hex_4d.hex_29.Thm_OAI_UniversalTensorSquare_sg2551

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,5,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1638 _root_.OAI.UniversalTensorSquare.sg2551

end UniversalTensorSquare
end
end OAI

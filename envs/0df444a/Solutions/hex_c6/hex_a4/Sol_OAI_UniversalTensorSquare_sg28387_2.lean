-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28387
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:23.066068+00:00
-- url     : https://prove2.me/submissions/976a944c-b3db-4592-9d9e-7d6bddec6c70

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_08.hex_99.Thm_OAI_UniversalTensorSquare_sg9892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,5,5,5,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9892

end UniversalTensorSquare
end
end OAI

-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9722
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:55.553579+00:00
-- url     : https://prove2.me/submissions/1c343d35-bb83-4131-90b7-6870a29e17c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,4,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI

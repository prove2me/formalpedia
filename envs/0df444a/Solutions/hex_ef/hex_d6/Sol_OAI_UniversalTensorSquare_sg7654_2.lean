-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7654
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:23.651647+00:00
-- url     : https://prove2.me/submissions/c5053bbc-0219-4014-beef-7b2dbf277cb8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890
import Theorems.hex_73.hex_44.Thm_OAI_UniversalTensorSquare_sg1016

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg890 _root_.OAI.UniversalTensorSquare.sg1016

end UniversalTensorSquare
end
end OAI

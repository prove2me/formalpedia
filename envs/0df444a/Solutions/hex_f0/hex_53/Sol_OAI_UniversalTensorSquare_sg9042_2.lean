-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:40.101498+00:00
-- url     : https://prove2.me/submissions/7095053c-7c2d-4baa-b803-acf99271798d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_12.hex_60.Thm_OAI_UniversalTensorSquare_sg5778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [5,5,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg5778

end UniversalTensorSquare
end
end OAI

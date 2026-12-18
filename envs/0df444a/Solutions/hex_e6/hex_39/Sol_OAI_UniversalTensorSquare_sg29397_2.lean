-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29397
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:16.450166+00:00
-- url     : https://prove2.me/submissions/eb4cd02a-831a-4933-a165-04fdbf6eb3ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_0e.hex_84.Thm_OAI_UniversalTensorSquare_sg878
import Theorems.hex_14.hex_1f.Thm_OAI_UniversalTensorSquare_sg15545

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,4,3,3,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [3,3,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg878
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15545

end UniversalTensorSquare
end
end OAI

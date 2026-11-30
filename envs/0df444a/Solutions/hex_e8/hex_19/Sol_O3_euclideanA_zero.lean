-- Prove2me | solution 1 for O3.euclideanA_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:26.771589+00:00
-- url     : https://prove2.me/submissions/93891b03-fa37-4707-8a3b-29024c93b3bb

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution : euclideanA 0 = 0 := rfl
end O3

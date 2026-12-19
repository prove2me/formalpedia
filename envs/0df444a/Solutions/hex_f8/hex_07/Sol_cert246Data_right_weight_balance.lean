-- Prove2me | solution 1 for cert246Data.right_weight_balance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:43.340452+00:00
-- url     : https://prove2.me/submissions/4a6a9334-da20-45bb-b1ce-3875ac1073ee

import Definitions.hex_c0.hex_3c.Def_PG246_RightIndex
import Definitions.hex_3e.hex_f6.Def_PG246_RightTransform
import Definitions.hex_7f.hex_7b.Def_PG246_PolynomialData
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 3000
theorem solution :
    cert246Data.rhsWeightEncodingCheck 1295 1504 25 10 1023 9 511 128
      (2 ^ 128 - 1) 8 255 256 (2 ^ 256 - 1) 256 cert246Data.sigEnc cert246Data.labelEnc
      cert246Data.rhsSourceLocationT cert246Data.coeffMag cert246Data.rhsWeightT = true := by
  exact Eq.refl true

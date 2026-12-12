-- Prove2me | solution 1 for NonlinearChoiDegreeD.k3_anomaly_integer_witness_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:17:24.147826+00:00
-- url     : https://prove2.me/submissions/3e93e610-2b44-4ec3-b6d0-ffaf465da5c6

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    k3QuadDen > 0 ∧
    (-k3QuadNum) * 130879702 = 37471253 * k3QuadDen ∧
    7 * (-k3QuadNum) > 2 * k3QuadDen ∧
    4 * (-k3QuadNum) > k3QuadDen := by
  decide

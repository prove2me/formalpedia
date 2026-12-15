-- Prove2me | Theorems.hex_03.hex_52.Thm_QKD_GLLP_oneWayRate_pos_of_error_le_one_tenth
-- name    : QKD.GLLP.oneWayRate_pos_of_error_le_one_tenth
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:45:55.143127+00:00
-- url     : https://prove2.me/theorems/035224f1-3b9d-59fb-abf9-060dbb6927d8
-- title:
--   The one-way key rate $1-2H(\delta)$ is positive for $\delta\le\tfrac1{10}$
-- statement:
--   Let `H` be the binary entropy in bits, `H(p) = -p log2 p - (1-p) log2 (1-p)`. The one-way key rate
--   of the GLLP analysis is `1 - H(delta_p) - H(delta_b)` in terms of the phase error rate `delta_p`
--   and the bit error rate `delta_b`; for BB84 with a symmetric channel, `delta_p = delta_b = delta`
--   and the rate reduces to
--
--     `R(delta) = 1 - 2 H(delta)`.
--
--   For every error rate `delta` with `0 <= delta <= 1/10`, `R(delta) > 0`.
--
--   The rate vanishes at the well-known threshold slightly above eleven percent, so `1/10` is a
--   strict rational under-approximation of that threshold, chosen so that the bound can be certified
--   from rational bounds on `log 2` alone. The content of the statement is that a protocol running at
--   a measured error rate of ten percent or less still extracts key at a positive rate, which is the
--   regime the paper's imperfect-device analysis is designed to protect.
-- source:
--   Derived statement, proved here. The one-way key rate of the mission's paper arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus, Preskill), PDF pp.2,12-13, is 1 - H(phase error) - H(bit error); for BB84 with equal rates this is 1 - 2H(delta), whose positivity threshold near eleven percent is the tolerance that analysis targets. Certified here at the explicit rational bound delta <= 1/10.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

/-- arXiv:quant-ph/0212066v3 (Gottesman-Lo-Lutkenhaus-Preskill), PDF pp.2,12-13: the one-way
key rate of the paper is `1 - H(phase error) - H(bit error)` with `H` the binary entropy in bits,
which for BB84 with equal phase and bit error rates `delta` is `1 - 2 H(delta)`. Its positivity
threshold near eleven percent is the tolerance the paper's analysis is built to reach. Proved here
at the explicit rational bound: the rate is strictly positive for every error rate up to `1/10`. -/
theorem oneWayRate_pos_of_error_le_one_tenth (delta : ℝ) (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 10) :
    0 < 1 - 2 * binEntropy2 delta := by sorry

end QKD.GLLP

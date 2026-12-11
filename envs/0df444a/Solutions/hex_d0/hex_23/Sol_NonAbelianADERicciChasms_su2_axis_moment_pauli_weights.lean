-- Prove2me | solution 1 for NonAbelianADERicciChasms.su2_axis_moment_pauli_weights
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:46:40.313815+00:00
-- url     : https://prove2.me/submissions/cd6e5e25-e369-4e7d-9db7-d251397301de

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (mu1 mu2 mu3 : Int) :
    ((mu2 + mu3) + (mu1 + mu3) - (mu1 + mu2) = 2 * mu3)
    ∧ ((mu1 + mu3) + (mu1 + mu2) - (mu2 + mu3) = 2 * mu1)
    ∧ ((mu2 + mu3) + (mu1 + mu2) - (mu1 + mu3) = 2 * mu2) := by
  omega

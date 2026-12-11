-- Prove2me | solution 1 for QuantumIonChannels.T29_hopf_equilibrium_current_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:21:40.913094+00:00
-- url     : https://prove2.me/submissions/3966f499-ed9f-4efc-a419-37bf634148b4

import Mathlib

theorem solution :
    let lam4 : Int := 1
    let gKgam4 : Int := 2
    let I_inw4 : Int := 4 * (1 * 1 * (5 - (-1))) / (2 * (2 + 1))
    (lam4 + gKgam4) * (-1) - I_inw4 = -7 := by decide

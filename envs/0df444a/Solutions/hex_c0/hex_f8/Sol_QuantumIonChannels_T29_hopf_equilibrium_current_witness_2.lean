-- Prove2me | solution 2 for QuantumIonChannels.T29_hopf_equilibrium_current_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:21:43.340131+00:00
-- url     : https://prove2.me/submissions/67d7efe1-b69e-46c7-9704-cbc6df7cb96a

theorem solution :
    let lam4 : Int := 1
    let gKgam4 : Int := 2
    let I_inw4 : Int := 4 * (1 * 1 * (5 - (-1))) / (2 * (2 + 1))
    (lam4 + gKgam4) * (-1) - I_inw4 = -7 := by
  decide

-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.bsm_sherman_morrison_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:03:35.317651+00:00
-- url     : https://prove2.me/submissions/33d72f45-509b-4807-af91-48566785f872

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (Sw Sig Phi d : Int)
    (hPhi : Sw * Phi = 1 + Sw * Sig) (hreg : Sw * Sig = d - 1) :
    Sw * Sig * (Sw * Phi) = (1 + Sw * Sig) * (Sw * Phi - 1) ∧
    Sw * Phi = d ∧
    Sw * (d - 1) = (d - 1) * Sw := by
  refine ⟨by grind, by omega, by grind⟩

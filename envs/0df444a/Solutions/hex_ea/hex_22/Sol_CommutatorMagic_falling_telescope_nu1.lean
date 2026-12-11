-- Prove2me | solution 1 for CommutatorMagic.falling_telescope_nu1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:34:50.663322+00:00
-- url     : https://prove2.me/submissions/3b96bc7e-7a85-48d4-b8cf-6d3c426a7c8c

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (d j : Nat) (h : j ≤ d) :
    fallingProd d j * (d + 1) = fallingProd (d + 1) j * (d + 1 - j) := by
  induction j with
  | zero => simp [fallingProd]
  | succ k ih =>
    have hk : k ≤ d := by omega
    have hstep := ih hk
    simp only [fallingProd]
    have hsub2 : d - k = d + 1 - (k + 1) := by omega
    rw [hsub2]
    calc (d + 1 - (k + 1)) * fallingProd d k * (d + 1)
        = (d + 1 - (k + 1)) * (fallingProd d k * (d + 1)) := by ac_rfl
      _ = (d + 1 - (k + 1)) * (fallingProd (d + 1) k * (d + 1 - k)) := by rw [hstep]
      _ = (d + 1 - k) * fallingProd (d + 1) k * (d + 1 - (k + 1)) := by ac_rfl

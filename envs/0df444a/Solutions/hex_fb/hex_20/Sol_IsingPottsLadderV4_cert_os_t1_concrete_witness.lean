-- Prove2me | solution 1 for IsingPottsLadderV4.cert_os_t1_concrete_witness
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:42:47.541304+00:00
-- url     : https://prove2.me/submissions/24bae9db-c383-4074-b0c7-7d2a98c6d3e4

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution :
    let W : Bool → Nat → Int := fun s i => if s then 5 + 2 * (i : Int) else 3 + (i : Int)
    osPairing W (osNullVec W false 1) (osNullVec W false 1) 2 = 0 ∧
    osPairing W (osNullVec W true 1) (osNullVec W true 1) 2 = 0 ∧
    osPairing W (fun s i => if s = false ∧ i = 0 then 1 else 0)
                (fun s i => if s = false ∧ i = 0 then 1 else 0) 2 = 9 := by
  decide

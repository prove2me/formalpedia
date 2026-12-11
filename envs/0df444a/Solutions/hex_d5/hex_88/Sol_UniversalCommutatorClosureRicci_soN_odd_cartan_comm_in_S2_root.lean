-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.soN_odd_cartan_comm_in_S2_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:30:34.391645+00:00
-- url     : https://prove2.me/submissions/590795a4-12f5-4fcc-a78d-5bf051c308cb

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution :
    ∀ r c : Fin 5, commE44A04 r.val c.val = -(anticomm5 0 2 2 4 r.val c.val) := by
  decide

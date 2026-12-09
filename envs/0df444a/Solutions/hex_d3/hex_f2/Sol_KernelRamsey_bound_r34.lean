-- Prove2me | solution 1 for KernelRamsey.bound_r34
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T17:19:28.101423+00:00
-- url     : https://prove2.me/submissions/b1e76bfa-2b2e-434b-9a50-d363b451cff0

import Mathlib
import Definitions.hex_70.hex_5f.Def_KernelRamsey_Mask
import Definitions.hex_c1.hex_ce.Def_KernelRamsey_Witnesses
import Theorems.hex_4a.hex_df.Thm_KernelRamsey_ramsey_avoidance
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open KernelRamsey

theorem solution : ∃ G : SimpleGraph (Fin 8), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 4 := ramsey_avoidance rows_r34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

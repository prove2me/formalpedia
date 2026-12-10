-- Prove2me | solution 1 for FermionicKyFanMultigraph.fermionic_split_beats_quasi_all_a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:41:00.677219+00:00
-- url     : https://prove2.me/submissions/211b7c54-fc99-4f5a-85c6-e2cbbb80ac02

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD
import Theorems.hex_87.hex_06.Thm_FermionicKyFanMultigraph_fermionic_resultant_norm

open FermionicKyFanMultigraph

theorem solution (a : Int) (ha : 1 ≤ a) :
    0 < 49 * (4 * a * a + 28 * a + 1) - (14 * a + 25) * (14 * a + 25) := by
  rw [fermionic_resultant_norm]
  omega

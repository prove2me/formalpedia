-- Prove2me | solution 1 for N4Code.not_all_odd_ideal_r2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:00.130671+00:00
-- url     : https://prove2.me/submissions/606aefaa-6fa2-4eee-9a70-a7071ad6fa5d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Odd k ∧ Odd k ∧ Odd (k - 1)) := by
  rintro ⟨h1, h2, h3⟩
  have hkne : ¬ Even k := (Nat.not_even_iff_odd).mpr h1
  rcases h3 with ⟨b, hb⟩
  have hke : Even k := by
    refine ⟨b + 1, ?_⟩
    omega
  exact hkne hke
end N4Code

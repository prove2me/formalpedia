-- Prove2me | solution 1 for N4Code.not_all_odd_ideal_r0a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:05.212068+00:00
-- url     : https://prove2.me/submissions/02eb8919-cc4c-41a6-966e-77096185b06c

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
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) :
    ¬ (Odd (k + 1) ∧ Odd (k + 1) ∧ Odd (k - 2)) := by
  rintro ⟨h1, h2, h3⟩
  rcases h1 with ⟨a, ha⟩
  rcases h3 with ⟨b, hb⟩
  omega
end N4Code

-- Prove2me | solution 1 for N4Code.even_sub_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:23.151794+00:00
-- url     : https://prove2.me/submissions/1acbe043-042f-4c83-9f3c-0b2cf7eefa4a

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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) : Even (n - 2) ↔ Even n := by
  constructor
  · intro he
    rcases he with ⟨q, hq⟩
    refine ⟨q + 1, ?_⟩
    omega
  · intro he
    rcases he with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by omega
    refine ⟨q - 1, ?_⟩
    omega
end N4Code

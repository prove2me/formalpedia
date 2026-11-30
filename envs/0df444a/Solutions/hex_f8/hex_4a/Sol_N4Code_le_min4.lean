-- Prove2me | solution 1 for N4Code.le_min4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:19.251018+00:00
-- url     : https://prove2.me/submissions/a419911a-ffed-4506-ab9a-c573ade507cc

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {x a b c d : ℕ} (h0 : x ≤ a) (h1 : x ≤ b) (h2 : x ≤ c) (h3 : x ≤ d) :
    x ≤ min a (min b (min c d)) := by
  exact le_min h0 (le_min h1 (le_min h2 h3))
end N4Code

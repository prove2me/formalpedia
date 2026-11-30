-- Prove2me | solution 1 for FirstPassageLinearTransport.boundedFirstPassage_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:25:42.089245+00:00
-- url     : https://prove2.me/submissions/4ea2efb5-2605-4efc-807f-f29001ffd65a

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Theorems.hex_20.hex_8c.Thm_FirstPassageLinearTransport_boundedFirstPassage_eq_find

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    orbit (boundedFirstPassage Y H n) n ≤ Y := by
  rw [boundedFirstPassage_eq_find h]
  exact (Nat.find_spec h).2
end FirstPassageLinearTransport

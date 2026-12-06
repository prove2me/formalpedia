-- Prove2me | Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
-- name    : QuantumLTF.Membership.Supplement.circuit_place_on_wires
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:26:02.160702+00:00
-- url     : https://prove2.me/theorems/4850af6d-68ce-537a-8a73-3eaa8f9581b5
-- title:
--   Gatewise placement preserves circuit size and exact embedded unitary
-- statement:
--   Relabeling every gate by a fixed injection of the original wires into a larger register preserves the gate count. Its resulting unitary is exactly the original circuit unitary on the selected wires, with the identity on the complement.
-- source:
--   Physical circuit placement for Krivcenko, Nguyen and de Wolf, Theorems 5.2, 5.6 and 5.8, arXiv:2609.40331v3.

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
open QAlgorithms

theorem QuantumLTF.Membership.Supplement.circuit_place_on_wires
    {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) :
    let placed : Circuit S n := c.map (fun g => ⟨g.gate,g.mem,g.wires.trans w⟩)
    placed.size = c.size ∧ placed.unitary = embedOp c.unitary w := by sorry
